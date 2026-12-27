-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.DiagonalPayloadBound
import OAI.Computability.BorderVNP.ShortenEpochSampleMean
import OAI.Computability.BorderVNP.CoverLorentzTile
import OAI.Computability.BorderVNP.CoverFrameProducts
import OAI.Computability.BorderVNP.CrossingCellBox
import OAI.Computability.BorderVNP.ShortenPackMotionMeanMeasure
import OAI.Computability.BorderVNP.PackedHistogramWords
import OAI.Computability.BorderVNP.BranchCurveDimension

-- OAI/Computability/BorderVNP/ShortenEpochRoundWires.lean
section

/-!
# The rounded active wire set and its endpoint histogram

Filtering the physical cable list by the old charge and then by the final
rounding event gives exactly the active edges of the new site realization.
The two Boolean labels in the rounding estimate are the actual two ends.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open BorderVNP.Cover BorderVNP.Shortening BorderVNP.Crossing Finset
open scoped Classical

variable {I : Type} [Fintype I] {d D : ℕ} {P R : Type*} {bits : P → ℕ} {p : Pack D P bits R}

/-- The physical site at the indicated end of a cable. -/
def endAt (N : Network D P bits) (e : N.Edge) (b : Bool) : N.Site :=
  if b then N.dst e else N.src e

/-- Active physical cables in the last segment pack. -/
abbrev Wires (p : Pack D P bits R) (ch : p.layout.Edge → Bool) := {e // ch e = true}

private theorem sum_wires {E A : Type*} [Fintype E] [AddCommMonoid A] (ch : E → Bool) (f : E → A) :
    (∑ e : {e // ch e = true}, f e.val) = ∑ e, if ch e then f e else 0 := by
  classical
  let F (e : E) := if ch e then f e else 0
  have hy : (∑ e : {e // ch e = true}, F e.val) = ∑ e : {e // ch e = true}, f e.val :=
    sum_congr rfl (fun e _ => by simp [F,e.property])
  have hn : (∑ e : {e // ¬ch e = true}, F e.val) = 0 := sum_eq_zero (fun e _ => by simp [F,e.property])
  change _ = ∑ e, F e
  rw [← Fintype.sum_subtype_add_sum_subtype (p := fun e => ch e = true) F,hy,hn,add_zero]

/-- Actual weighted length is a sum over the physically charged cable subtype. -/
theorem length_as_sum {l : ℕ} (pos : p.layout.Site → SurfaceHost I l)
    (ch : p.layout.Edge → Bool) :
    (∑ e : Wires p ch, (p.layout.width e.val : ℝ)*dist (pos (p.layout.src e.val)) (pos (p.layout.dst e.val))) =
      chargedLength p.layout pos ch := sum_wires ch (fun e => (p.layout.width e : ℝ)*dist (pos (p.layout.src e)) (pos (p.layout.dst e)))

/-- Changing a rounded endpoint is exactly changing its tile address. -/
theorem failure_address (x y : SurfaceHost I (d+1)) :
    coordinateRoundingFailure d (fun k => x k) (fun k => y k) =
    if productAddress d x = productAddress d y then 0 else 1 := by
  classical
  unfold coordinateRoundingFailure
  congr 1
  apply propext
  constructor
  · intro h
    funext k
    have hk := congrArg (surfaceAddress d) (congrFun h k)
    simpa only [productAddress,surfaceAddress_roundedSite] using hk
  · intro h
    funext k
    exact congrArg (deckSite d) (congrFun h k)

variable {L : ℝ}

/-- The returned width and histogram are exactly those of the rounded site realization.
This also counts the source and destination separately for a directed cable. -/
theorem final_wire_identities (pos : p.layout.Site → SurfaceHost I (d+1)) (ch : p.layout.Edge → Bool)
    (s : SiteRoutes p I d L)
    (hs : ∀ v, reduceMove d (s.origin v) = productAddress d (pos v))
    (hc : ∀ e, s.active e ↔ ch e ∧ productAddress d (pos (p.layout.src e)) ≠ productAddress d (pos (p.layout.dst e))) :
    let keep (e : Wires p ch) := (p.layout.width e.val : ℝ)*coordinateRoundingFailure d
      (fun k => pos (p.layout.src e.val) k) (fun k => pos (p.layout.dst e.val) k)
    let ends (b : Wires p ch × Bool) (k : I) := surfaceAddress d
      (roundedSite d (pos (endAt p.layout b.1.val b.2) k))
    s.nonlocalWidth = ∑ e, keep e ∧ s.incidence = tileMass ends (fun b => keep b.1) := by
  classical
  let a (v : p.layout.Site) := productAddress d (pos v)
  let f (e : p.layout.Edge) := (p.layout.width e : ℝ) * coordinateRoundingFailure d
    (fun k => pos (p.layout.src e) k) (fun k => pos (p.layout.dst e) k)
  have hf (e : p.layout.Edge) : (if s.active e then (p.layout.width e : ℝ) else 0) =
      if ch e then f e else 0 := by
    dsimp [f]; rw [failure_address]
    split_ifs <;> simp_all
  constructor
  · change (∑ e, if s.active e then (p.layout.width e : ℝ) else 0) = ∑ e : Wires p ch, f e.val
    rw [sum_wires]; exact sum_congr rfl (fun e _ => hf e)
  · funext t
    simp only [SiteRoutes.incidence, SiteRoutes.sourceAddress, hs, tileMass, surfaceAddress_roundedSite,
      Fintype.sum_prod_type, Fintype.sum_bool, endAt, Bool.false_eq_true, ↓reduceIte, sum_add_distrib]
    have H (site : p.layout.Edge → p.layout.Site) :
        (∑ e : s.Active, if a (site e.val) = t then (p.layout.width e.val : ℝ) else 0) =
          ∑ e : Wires p ch, if a (site e.val) = t then f e.val else 0 := by
      rw [sum_wires s.active (fun e => if a (site e) = t then (p.layout.width e : ℝ) else 0),
        sum_wires ch (fun e => if a (site e) = t then f e else 0)]
      apply sum_congr rfl
      intro e _
      by_cases h : a (site e) = t
      · simpa only [h,ite_true] using hf e
      · simp [h]
    rw [add_comm]
    exact congrArg₂ (· + ·) (H p.layout.dst) (H p.layout.src)

/-- Physical midpoint population on the last segment pack, including its actual depth. -/
noncomputable def midpointMass {l : ℕ} (hl : 0 < l) (pos : p.layout.Site → SurfaceHost I l)
    (ch : p.layout.Edge → Bool) :=
  tileMass (fun e : Wires p ch => fun k => addressAt l hl
    (surfaceMidpoint (pos (p.layout.src e.val)) (pos (p.layout.dst e.val)) k)) (fun e => (p.layout.width e.val : ℝ))

end Epoch.Round

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochRoundFinish.lean
section

/-!
# Final motion and site realization of an actual pack

The length-to-site coefficient is fixed before the finite length alphabet.
The site budget is chosen before that alphabet as well. All bounds on width,
incidence, and retained public or expanded records refer to the same motion
and to the same algebraic pack, including its unchanged coefficient tables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open BorderVNP.Cover BorderVNP.Cover.Frame BorderVNP.Shortening BorderVNP.Crossing Finset
open scoped Classical

/-- The final physical site realization. Its type pins the underlying tensor to the given
input segment pack. The level loss and all concentration and record factors are uniform
over cover depth and network size. -/
theorem final_site_rounding :
    ∃ C ≥ (0:ℝ), ∀ (I : Type) [Fintype I] (h : ℝ), ∃ L > (0:ℝ),
    (∀ s : I → gamma 1, s ≠ 1 → (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) → s ∈ allowedMoves I L) ∧
    ∀ {T : Type} [Fintype T] (r : T → ℝ), (∀ j, 0 ≤ r j) → (∀ j, 4*r j ≤ 1) → (∀ j, r j ≤ h) →
    ∃ (a m N H : ℕ) (u : Fin m → SL) (hu : ∀ i, Clears (u i) a),
    ∀ d {D : ℕ} {P R : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits R)
      (pos : p.layout.Site → SurfaceHost I (d+2+2*a)) (ch : p.layout.Edge → Bool)
      (tag : Wires p ch → T),
      (∀ e : Wires p ch, dist (pos (p.layout.src e.val)) (pos (p.layout.dst e.val)) = r (tag e)) →
    ∃ (σ : I → Fin m) (s : SiteRoutes p I (d+1) L),
      let moved (v : p.layout.Site) := productMotion (d+2) (Equiv.refl _) (fun k => hu (σ k)) (pos v)
      (∀ v k, s.site v k = roundedSite (d+1) (moved v k)) ∧
      (∀ e, s.active e ↔ ch e ∧ productAddress (d+1) (moved (p.layout.src e)) ≠
        productAddress (d+1) (moved (p.layout.dst e))) ∧
      s.nonlocalWidth ≤ Fintype.card I*C*chargedLength p.layout pos ch ∧
      s.incidenceConcentration ≤ 2*N*tileConcentration (midpointMass (by omega) pos ch) ∧
      ∀ (ex : Bool) (prior payload : p.layout.Site → ℕ) (M : ℕ),
        (∀ t, localRecords p.layout ex prior payload (fun v => (fun k =>
          addressAt (d+2+2*a) (by omega) (pos v k)) = t) ≤ M) →
        ∀ t, localRecords p.layout ex prior payload (fun v => reduceMove (d+1) (s.origin v) = t) ≤ H*M := by
  classical
  obtain ⟨C,hC,hchoose⟩ := finite_site_rounding_bounds
  refine ⟨C,hC,?_⟩
  intro I _ h
  obtain ⟨L,hL,hgen,hroutes⟩ := rounded_site_routes (I := I) h
  refine ⟨L,hL,hgen,?_⟩
  intro T _ r hr h4 hlen
  obtain ⟨a,m,u,hu,hn⟩ := hchoose r hr h4
  obtain ⟨N,select⟩ := hn (I := I) (max h 0)
  obtain ⟨H,hload⟩ := final_round_record_bounds a I
  refine ⟨a,m,N,H,u,hu,?_⟩
  intro d D P R _ bits p pos ch tag he
  let w (e : Wires p ch) := (p.layout.width e.val : ℝ)
  let center (e : Wires p ch) := surfaceMidpoint (pos (p.layout.src e.val)) (pos (p.layout.dst e.val))
  let ends (b : Wires p ch × Bool) := pos (endAt p.layout b.1.val b.2)
  have hab (e : Wires p ch) (k : I) : dist (ends (e,false) k) (ends (e,true) k) ≤ r (tag e) :=
    (PiLp.dist_apply_le _ _ k).trans_eq (he e)
  have hne (b : Wires p ch × Bool) (k : I) : dist (center b.1 k) (ends b k) ≤ max h 0 := by
    apply (PiLp.dist_apply_le (center b.1) (ends b) k).trans
    obtain ⟨e,t⟩ := b
    have hh := hlen (tag e)
    have hm := surfaceMidpoint_dist (pos (p.layout.src e.val)) (pos (p.layout.dst e.val))
    rw [he e] at hm
    cases t
    · change dist _ (pos (p.layout.src e.val)) ≤ _
      rw [hm.1]; linarith [hr (tag e),le_max_left h 0]
    · change dist _ (pos (p.layout.dst e.val)) ≤ _
      rw [hm.2]; linarith [hr (tag e),le_max_left h 0]
  obtain ⟨σ,hwidth,hinc⟩ := select d tag w (fun _ => Nat.cast_nonneg _) (fun e k => center e k)
    (fun b k => ends b k) hab hne
  let moved (v : p.layout.Site) := productMotion (d+2) (Equiv.refl _) (fun k => hu (σ k)) (pos v)
  have hshort (e : p.layout.Edge) (hc : ch e) : dist (moved (p.layout.src e)) (moved (p.layout.dst e)) ≤ h :=
    (productMotion_dist_le _ _ _ _ _).trans ((he ⟨e,hc⟩).le.trans (hlen (tag ⟨e,hc⟩)))
  obtain ⟨s,hs,hc,hsites⟩ := hroutes p moved ch hshort
  obtain ⟨hb,hx⟩ := final_wire_identities moved ch s hs hc
  refine ⟨σ,s,hsites,hc,?_,?_,?_⟩
  · rw [hb,← length_as_sum pos ch]
    simpa [← he,w,ends,endAt,moved,productMotion] using hwidth
  · unfold SiteRoutes.incidenceConcentration
    rw [hx]
    convert! hinc using 1
  · intro ex prior payload M hM t
    simp only [hs]
    have hz := hload d (fun k => u (σ k)) (fun k => hu (σ k)) p.layout pos prior payload ex M hM t
    simp only [surfaceAddress_roundedSite] at hz
    convert! hz using 2

end Epoch.Round

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenFramedPlacement.lean
section

/-!
# A common pack motion acts on actual framed segment endpoints

A catalogued oriented cable has one midpoint frame in each factor, chosen
from its tangent direction, and one lift of its tile name. A pack sample
permutes the factors, applies the sampled Hecke words and then translates
by the sampled deck name. The geometry uses the same quotient frames and
relative chart as the bin probabilities.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Framed

open Cover BorderVNP.Cover.Frame Epoch Hecke Set UpperHalfPlane
open scoped Classical Matrix

variable {I : Type*} [Fintype I] {n d : ℕ}

/-- The component speeds of an oriented segment type. -/
noncomputable def speed (s : Catalog.SegmentType I) (i : I) : ℝ := ‖s.direction i‖

/-- The actual pre-motion frame for the endpoint chart, including its input tile lift. -/
noncomputable def sourceFrame (s : Catalog.SegmentType I) (b : I → gamma 1) (p : Equiv.Perm I) (i : I) : SL :=
  gammaSL 1 (b (p i)) * frameOfTangent (s.center (p i)) (s.direction (p i))

/-- The componentwise group elements of a single sampled Hecke word tuple. -/
noncomputable def wordMatrix (w : ProductSample (lattice 1) elliptic I n) (i : I) : SL :=
  Hecke.motion (step (lattice 1) elliptic) (w i).1.val (w i).2

omit [Fintype I] in
/-- All component words are cleared at the same depth, including the shorter words. -/
theorem wordMatrix_clears (w : ProductSample (lattice 1) elliptic I n) (i : I) :
    Clears (wordMatrix w i) n := (clears_motion _ _).mono (Nat.le_of_lt_succ (w i).1.isLt)

/-- Center tile before post-translation, using exactly the carry of the moved frame. -/
noncomputable def movedCarry (s : Catalog.SegmentType I) (b : I → gamma 1) (p : Equiv.Perm I)
    (w : ProductSample (lattice 1) elliptic I n) (i : I) : Deck d :=
  (frameCarry (wordMatrix w i * sourceFrame s b p i) : Deck d)

/-- The charted midpoint and direction used by the actual pack-sample bin test. -/
noncomputable def configuration (s : Catalog.SegmentType I) (b : I → gamma 1)
    (p : Equiv.Perm I) (w : ProductSample (lattice 1) elliptic I n) :
    HyperbolicHost I × PiLp 2 (fun _ : I => ℂ) :=
  segmentChart (speed s) p (productPoint (lattice 1) elliptic n (sourceFrame s b p) w)

/-- All represented centers lie in the product of the closed base Dirichlet tiles. -/
def window (I : Type*) : Set (HyperbolicHost I) := {x | ∀ i, x i ∈ dirichlet 1}

/-- The tie-resolved position window for relative frames, with boundary representatives
assigned before classifying cables by tile. -/
def relativeWindow (I : Type*) : Set (HyperbolicHost I) := {x | ∀ i, x i ∈ planeTile 0}

omit [Fintype I] in
/-- The Borel relative window lies in the common compact Dirichlet window. -/
theorem relativeWindow_subset : relativeWindow I ⊆ window I := fun _ hx i => (hx i).1

omit [Fintype I] in
/-- The common center window is compact. -/
theorem window_compact : IsCompact (window I) := by
  have hc := isCompact_univ_pi (fun _ : I => dirichlet_compact 1)
  convert hc.image (PiLp.continuous_toLp 2 (fun _ : I => ℍ)) using 1
  ext x
  constructor
  · intro hx
    exact ⟨WithLp.ofLp x,fun i _ => hx i,rfl⟩
  · rintro ⟨v,hv,rfl⟩ i
    exact hv i (mem_univ i)

/-- The actual center lies in the exact position tile in every factor. -/
theorem configuration_center (s : Catalog.SegmentType I) (b : I → gamma 1)
    (p : Equiv.Perm I) (w : ProductSample (lattice 1) elliptic I n) (i : I) :
    (configuration s b p w).1 i ∈ planeTile 0 :=
  relativeFrame_mem (wordMatrix w i * sourceFrame s b p i)

/-- The relative direction tested by the bins has exactly unit product norm. -/
theorem configuration_unit (s : Catalog.SegmentType I) (b : I → gamma 1)
    (p : Equiv.Perm I) (w : ProductSample (lattice 1) elliptic I n) :
    ‖(configuration s b p w).2‖ = 1 := by
  have he (i : I) : ‖(configuration s b p w).2 i‖ = ‖s.direction (p i)‖ := by
    change ‖‖s.direction (p i)‖ • ((positionAngle _).2 : ℂ)‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),Circle.norm_coe,mul_one]
  have eq : ‖(configuration s b p w).2‖^2 = ‖s.direction‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp_rw [he]
    exact Equiv.sum_comp p (fun j => ‖s.direction j‖^2)
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp eq).trans s.unit

omit [Fintype I] in
/-- The product of a deck post-translation and a sampled word is a valid surface motion. -/
theorem sample_clears (s : PackSample (lattice 1) elliptic I d n) (i : I) :
    Clears (gammaSL 1 (s.2.2 i).out * wordMatrix s.2.1 i) n := by
  simpa using (clears_lattice 1 (g := gammaSL 1 (s.2.2 i).out) ⟨_,rfl⟩).mul (wordMatrix_clears s.2.1 i)

/-- Apply the full sample, including its factor permutation and left post-translation,
to one point. The same function acts on every site of a pack. -/
noncomputable def sampleMove (s : PackSample (lattice 1) elliptic I d n) :
    SurfaceHost I (d+2*n) → SurfaceHost I d := productMotion d s.1 (sample_clears s)

omit [Fintype I] in
/-- Direct image on lifts before relative normalization, for use on retained sites. -/
theorem sampleMove_projection (s : PackSample (lattice 1) elliptic I d n) (x : HyperbolicHost I) :
    sampleMove s (productProjection _ x) =
      productProjection d (translatePoint (fun i => (s.2.2 i).out) (Catalog.motion s.1 (wordMatrix s.2.1) x)) := by
  ext1 i
  change projectPoint d ((gammaSL 1 (s.2.2 i).out * wordMatrix s.2.1 i) • x (s.1 i)) = _
  rw [mul_smul]; rfl

private theorem project_equal_reps (a b : gamma 1) (e : (a : Deck d) = b) (x : ℍ) :
    projectPoint d (gammaSL 1 a • x) = projectPoint d (gammaSL 1 b • x) := by
  have h := QuotientGroup.eq.mp e
  have h' : b.val * a.val⁻¹ ∈ gamma d := (gammaNormal d).mem_comm h
  apply Quotient.sound
  refine ⟨⟨b.val*a.val⁻¹,h'⟩,?_⟩
  change gammaSL 1 (b*a⁻¹) • (gammaSL 1 a • x) = _
  rw [map_mul,map_inv,mul_smul,inv_smul_smul]

/-- The integral representative used for installing a canonical site at a sampled
absolute tile. -/
noncomputable def deckRep (t : I → Deck d) (i : I) : gamma 1 := (t i).out

/-- Both signs of the whole moved geodesic are reconstructed by the actual relative
chart and a *single* absolute tile shift. This equality also holds at intermediate times. -/
theorem projects_line (s : Catalog.SegmentType I) (b : I → gamma 1)
    (sample : PackSample (lattice 1) elliptic I d n) (t : ℝ) :
    let conf := configuration s b sample.1 sample.2.1
    let tile := shiftedAddress sample.2.2 (movedCarry s b sample.1 sample.2.1)
    sampleMove sample (productProjection (d+2*n) (translatePoint b (shiftTo s.center (productLine s.direction t)))) =
      productProjection d (translatePoint (deckRep tile) (shiftTo conf.1 (productLine conf.2 t))) := by
  intro conf tile
  let p := sample.1
  let w := sample.2.1
  let f (i : I) := wordMatrix w i * sourceFrame s b p i
  let rel (i : I) := relativeFrame (f i)
  have hsrc := framePoint_ofTangent s.center s.direction t
  have hchart : framePoint (speed s ∘ p) rel t = shiftTo conf.1 (productLine conf.2 t) :=
    framePoint_chart _ (fun i => norm_nonneg _) rel t
  rw [← hsrc,← hchart]
  ext1 i
  let z := tangentLine 1 (t * speed s (p i))
  change projectPoint d ((gammaSL 1 (sample.2.2 i).out * wordMatrix w i) •
    (gammaSL 1 (b (p i)) • (frameOfTangent (s.center (p i)) (s.direction (p i)) • z))) =
    projectPoint d (gammaSL 1 (deckRep tile i) • (rel i • z))
  have eq : gammaSL 1 (frameCarry (f i)) * rel i = f i := carry_mul_relative _
  have he : (((sample.2.2 i).out * frameCarry (f i) : gamma 1) : Deck d) = deckRep tile i := by
    rw [QuotientGroup.mk_mul,QuotientGroup.out_eq']
    exact (QuotientGroup.out_eq' (tile i)).symm
  have rep := project_equal_reps _ _ he (rel i • z)
  calc
    _ = projectPoint d (gammaSL 1 (sample.2.2 i).out • (f i • z)) := by simp [f,sourceFrame,mul_smul]
    _ = projectPoint d (gammaSL 1 ((sample.2.2 i).out * frameCarry (f i)) • (rel i • z)) := by
      rw [map_mul,mul_smul (gammaSL 1 (sample.2.2 i).out) (gammaSL 1 (frameCarry (f i))) (rel i • z), ← mul_smul (gammaSL 1 (frameCarry (f i))) (rel i) z,eq]
    _ = _ := rep

end Shortening.Framed

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenFramedEndpoints.lean
section

/-!
# Signed slots and true quotient lengths for sampled packs

The measured direction bin uses `true` for the negative end of the geodesic.
After decoding its tile shift and relative direction, both resulting points
are exactly the old slots moved by the whole-pack sample. On sufficiently
deep surfaces the common short length is preserved exactly.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Framed

open Cover BorderVNP.Cover.Frame Epoch Crossing Hecke Set
open scoped Classical

variable {D d n : ℕ} {I : Type*} [Fintype I]

omit [Fintype I] in
private theorem productLine_neg (v : PiLp 2 (fun _ : I => ℂ)) (t : ℝ) :
    productLine (-v) t = productLine v (-t) := by
  ext1 i
  change tangentLine (unitDirection (-(v i))) (t * ‖-(v i)‖) =
    tangentLine (unitDirection (v i)) ((-t)*‖v i‖)
  by_cases h : v i = 0
  · simp [h,tangentLine]
  · simp [tangentLine,unitDirection,h,neg_mul,smul_neg,neg_smul]

/-- Projection at the specified absolute output tile. -/
noncomputable def tileProject (t : I → Deck d) (x : HyperbolicHost I) : SurfaceHost I d :=
  productProjection d (translatePoint (deckRep t) x)

/-- Installing a lifted pattern cannot increase distances in the quotient. -/
theorem tileProject_nonexpanding (t : I → Deck d) (x y : HyperbolicHost I) :
    dist (tileProject t x) (tileProject t y) ≤ dist x y :=
  (productProjection_dist_le _ _ _).trans_eq ((translatePoint_isometry _).dist_eq _ _)

/-- The data supplied to the canonical placement construction for a moved cable. -/
noncomputable def record {S : Type} (s : Catalog.SegmentType (Cube D)) (kind : S)
    (b : Cube D → gamma 1) (sample : PackSample (lattice 1) elliptic (Cube D) d n) :
    CanonicalPlacement.Segment (Cube D → Deck d) S (relativeWindow (Cube D)) where
  tile := shiftedAddress sample.2.2 (movedCarry s b sample.1 sample.2.1)
  kind := kind
  center := (configuration s b sample.1 sample.2.1).1
  direction := (configuration s b sample.1 sample.2.1).2
  mem := configuration_center s b sample.1 sample.2.1
  norm := configuration_unit s b sample.1 sample.2.1

/-- The point read from either signed slot of the sampled segment is exactly
the point obtained by moving its corresponding input endpoint. -/
theorem projects {S : Type} (s : Catalog.SegmentType (Cube D)) (kind : S)
    (b : Cube D → gamma 1) (sample : PackSample (lattice 1) elliptic (Cube D) d n) (neg : Bool) :
    let y := record s kind b sample
    tileProject y.tile (endpoint y.center y.direction s.radius neg) =
      sampleMove sample (productProjection _ (translatePoint b (if neg then s.ends.1 else s.ends.2))) := by
  intro y
  cases neg with
  | false => exact (projects_line s b sample s.radius).symm
  | true =>
    change tileProject y.tile (shiftTo y.center (productLine (-y.direction) s.radius)) = _
    rw [productLine_neg]
    exact (projects_line s b sample (-s.radius)).symm

/-- On deep levels the actual distance between the moved quotient endpoints equals
the length measured in the lifted segment catalog, uniformly in every listed motion. -/
theorem eventually_length (R : ℝ) (hR : 0 ≤ R) :
    ∃ l, ∀ d ≥ l, ∀ n (s : Catalog.SegmentType I) (b : I → gamma 1)
      (sample : PackSample (lattice 1) elliptic I d n), 2*s.radius ≤ R →
      dist (sampleMove sample (productProjection _ (translatePoint b s.ends.1)))
        (sampleMove sample (productProjection _ (translatePoint b s.ends.2))) = 2*s.radius := by
  obtain ⟨l,hl⟩ := eventually_productProjection_isometry (I := I) R
  refine ⟨l,?_⟩
  intro d hd n s b sample hr
  let c := configuration s b sample.1 sample.2.1
  let a := deckRep (shiftedAddress sample.2.2 (movedCarry s b sample.1 sample.2.1))
  let pos (t : ℝ) := translatePoint a (shiftTo c.1 (productLine c.2 t))
  have hdist : dist (pos (-s.radius)) (pos s.radius) = 2*s.radius := by
    rw [show dist (pos (-s.radius)) (pos s.radius) =
      dist (productLine c.2 (-s.radius)) (productLine c.2 s.radius) by
        unfold pos; rw [(translatePoint_isometry a).dist_eq,(shiftTo_isometry c.1).dist_eq]]
    rw [dist_productLine,configuration_unit,mul_one,show -s.radius-s.radius = -(2*s.radius) by ring,
      abs_neg,abs_of_nonneg (by linarith [s.positive])]
  have hnear : pos s.radius ∈ Metric.closedBall (pos (-s.radius)) R := by
    change dist (pos s.radius) (pos (-s.radius)) ≤ R
    rw [dist_comm,hdist]; exact hr
  have hs := (hl d hd (pos (-s.radius))).dist_eq
    ⟨pos (-s.radius),Metric.mem_closedBall_self hR⟩ ⟨pos s.radius,hnear⟩
  change dist (productProjection d (pos (-s.radius))) (productProjection d (pos s.radius)) =
    dist (pos (-s.radius)) (pos s.radius) at hs
  change dist (sampleMove sample (productProjection _ (translatePoint b (shiftTo s.center (productLine s.direction (-s.radius))))))
    (sampleMove sample (productProjection _ (translatePoint b (shiftTo s.center (productLine s.direction s.radius))))) = _
  rw [projects_line,projects_line]
  exact hs.trans hdist

/-- Public numbering of the finite Hecke candidate list, prepared independently of the seed charts. -/
noncomputable def sampleNames (I : Type*) [Fintype I] (n : ℕ) :
    (Equiv.Perm I × ProductSample (lattice 1) elliptic I n) ≃
      Fin (Fintype.card (Equiv.Perm I × ProductSample (lattice 1) elliptic I n)) :=
  Fintype.equivFin _

/-- A finite catalog of moves used by the iteration depends only on the word cutoff
and the seed table, independently of the level at which the moves are applied. -/
noncomputable def samplePattern (I : Type*) [Fintype I] (D n bins : ℕ) (chart : Fin bins → SeedChart I D) :
    Catalog.Pattern I D := by
  classical
  let M := Equiv.Perm I × ProductSample (lattice 1) elliptic I n
  let e := sampleNames I n
  exact
    { moves := Fintype.card M
      depth := n
      perm := fun m => (e.symm m).1
      matrix := fun m => wordMatrix (e.symm m).2
      clears := fun m => wordMatrix_clears (e.symm m).2
      bins := bins
      chart := chart }

/-- Identify the catalog entry for the chosen permutation and words, leaving the
variable final deck translation outside the finite pattern. -/
theorem samplePattern_move (D bins : ℕ) (chart : Fin bins → SeedChart I D)
    (s : PackSample (lattice 1) elliptic I d n) :
    ∃ j : Fin (samplePattern I D n bins chart).moves, ∀ x : HyperbolicHost I,
      sampleMove s (productProjection _ x) = productProjection d
        (translatePoint (deckRep s.2.2) (Catalog.motion ((samplePattern I D n bins chart).perm j)
          ((samplePattern I D n bins chart).matrix j) x)) := by
  let e := sampleNames I n
  refine ⟨e (s.1,s.2.1),?_⟩
  intro x
  simp only [samplePattern,e,Equiv.symm_apply_apply]
  exact sampleMove_projection s x

end Shortening.Framed

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenFramedPacks.lean
section

/-!
# Canonical placement and actual bin tags of a parallel pack

The source catalog records both lifts of each active input cable, using one
common integral translation for the two ends. The same sampled motion is
applied to all sites of a copy. The resulting physical placement is indexed
by exactly the bins appearing in the rational Hecke and deck mean.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Framed

open Cover BorderVNP.Cover.Frame Hecke Epoch Crossing Packing PackMotions
open scoped Classical

variable {D copies d n : ℕ} {P S : Type} {bits : P → ℕ} {K : Type*}
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (kind : Active input active → S) (shape : Active input active → Catalog.SegmentType (Cube D))
    (b : Active input active → Cube D → gamma 1)
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) d n)

/-- Physical segment records for the disjoint union of all copies with their individually
chosen whole-pack motions. -/
noncomputable def parallelData (c : (parallelPacks input).layout.Edge) :
    Option (CanonicalPlacement.Segment (Cube D → Deck d) S (relativeWindow (Cube D))) :=
  if h : active c.1 c.2 then
    let w : Active input active := ⟨c.1,c.2,h⟩
    some (record (shape w) (kind w) (b w) (ω c.1))
  else none

/-- The canonical bin of each cable in the parallel network is the exact sampled
bin counted by the arithmetic Hecke/deck mean. -/
theorem parallel_bin (r : S → ℝ) {η : ℝ} (C : ∀ s, BinChart D (relativeWindow (Cube D)) (r s) η) :
    CanonicalPlacement.bin r C (parallelPacks input) (parallelData input active kind shape b ω) =
      jointBin input (sampledBin input active (speed ∘ shape)
        (fun w x => (⟨kind w,(C (kind w)).code x⟩ : Σ k, Fin (C k).bins))
        (fun w => sourceFrame (shape w) (b w)) (fun w => movedCarry (shape w) (b w))) ω := by
  funext c
  by_cases hc : active c.1 c.2
  · simp [CanonicalPlacement.bin,parallelData,jointBin,sampledBin,hc]
    rfl
  · simp [CanonicalPlacement.bin,parallelData,jointBin,sampledBin,hc]

/-- The selected pack samples applied to the original sites of the input copies. -/
noncomputable def movedOld (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n))
    (v : (parallelPacks input).layout.Site) : SurfaceHost (Cube D) d :=
  sampleMove (ω v.1) (sites v.1 v.2)

/-- On sufficiently deep covers the chart records of all copies realize the actual moved
sites and preserve true quotient lengths. The depth threshold is selected before the
motion words, deck labels, catalog, and network. -/
theorem parallel_realizes (R : ℝ) (hR : 0 ≤ R) :
    ∃ l, ∀ d ≥ l, ∀ n copies {P : Type} {bits : P → ℕ} (input : Fin copies → Pack D P bits K)
      (active : ∀ i, (input i).layout.Edge → Bool)
      (kind : Active input active → S) (shape : Active input active → Catalog.SegmentType (Cube D))
      (b : Active input active → Cube D → gamma 1) (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) d n)
      (r : S → ℝ) (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n)),
      (∀ w, (shape w).radius = r (kind w)) → (∀ w, 2*(shape w).radius ≤ R) →
      (∀ w : Active input active, productProjection _ (translatePoint (b w) (shape w).ends.1) =
        sites w.1 ((input w.1).layout.src w.2.val)) →
      (∀ w : Active input active, productProjection _ (translatePoint (b w) (shape w).ends.2) =
        sites w.1 ((input w.1).layout.dst w.2.val)) →
      CanonicalPlacement.Realizes r (parallelPacks input) (parallelData input active kind shape b ω)
        (movedOld input ω sites) (tileProject (d := d)) := by
  obtain ⟨l,hl⟩ := eventually_length (I := Cube D) R hR
  refine ⟨l,?_⟩
  intro d hd n copies P bits input active kind shape b ω r sites hk hr hs ht
  have get {c : (parallelPacks input).layout.Edge} {y}
      (hy : parallelData input active kind shape b ω c = some y) :
      ∃ h : active c.1 c.2, let w : Active input active := ⟨c.1,c.2,h⟩
        y = record (shape w) (kind w) (b w) (ω c.1) := by
    by_cases h : active c.1 c.2
    · exact ⟨h,(Option.some.inj (by simpa [parallelData,h] using hy)).symm⟩
    · simp [parallelData,h] at hy
  constructor
  · intro c y hy
    obtain ⟨h,rfl⟩ := get hy
    let w : Active input active := ⟨c.1,c.2,h⟩
    have he := projects (shape w) (kind w) (b w) (ω c.1) true
    simp only [ite_true] at he
    rw [hs w] at he
    change tileProject _ (endpoint _ _ (r (kind w)) true) = _
    rw [← hk w]
    exact he
  · intro c y hy
    obtain ⟨h,rfl⟩ := get hy
    let w : Active input active := ⟨c.1,c.2,h⟩
    have he := projects (shape w) (kind w) (b w) (ω c.1) false
    simp only [Bool.false_eq_true,ite_false] at he
    rw [ht w] at he
    change tileProject _ (endpoint _ _ (r (kind w)) false) = _
    rw [← hk w]
    exact he
  · intro c y hy
    obtain ⟨h,rfl⟩ := get hy
    let w : Active input active := ⟨c.1,c.2,h⟩
    have he := hl d hd n (shape w) (b w) (ω c.1) (hr w)
    rw [hs w,ht w,hk w] at he
    exact he

end Shortening.Framed

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPreparedBins.lean
section

/-!
# Preparing the short segment types and their canonical charts

For a fixed upper bound on all wire lengths, the relative sites determine a
finite list of types valid at every congruence level. We discard types longer
than the common upper bound before choosing a chart. This gives the same
positive scale throughout all the rounds of an epoch, including when the set
of relative sites changes after every profile replacement.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch Cover Cover.Frame Hecke Set MeasureTheory Filter Packing
open scoped Topology Classical

variable {D : ℕ}

/-- The catalog radius measures exactly half of the distance between its two lifted endpoints. -/
theorem Catalog.SegmentType.dist_ends {I : Type*} [Fintype I] (s : Catalog.SegmentType I) :
    dist s.ends.1 s.ends.2 = 2*s.radius := by
  change dist (shiftTo s.center _) (shiftTo s.center _) = _
  rw [(shiftTo_isometry s.center).dist_eq,dist_productLine,s.unit,mul_one,
    show -s.radius-s.radius = -(2*s.radius) by ring,abs_neg,abs_of_nonneg (by linarith [s.positive])]

/-- Finite public geometric data chosen for one combining round. No field
coefficients, packet width, fan-in, cover level or profile histogram enter this list. -/
structure PreparedBins (D : ℕ) (S : Finset (HyperbolicHost (Cube D))) (h η : ℝ) where
  /-- Finite ordered type list. -/
  types : Finset (Catalog.SegmentType (Cube D))
  /-- One reserved public type provides an address for inactive cable descriptors. -/
  nonempty : types.Nonempty
  /-- Every prepared type is short at the common scale. -/
  short : ∀ t ∈ types, t.radius ≤ h
  /-- Every actual nonconstant cable of length at most `2h` appears at every level. -/
  represents : ∀ d (x y : SurfaceHost (Cube D) (d+1)),
    Catalog.relative d x ∈ S → Catalog.relative d y ∈ S → x ≠ y → dist x y ≤ 2*h →
    ∃ t ∈ types, Catalog.Realizes x y t.ends
  /-- The canonical chart at each prepared segment type. -/
  chart : ∀ t : types, BinChart D (Framed.relativeWindow (Cube D)) t.val.radius η
  /-- Even boundary representatives use the tie-resolved base tile. -/
  relative : ∀ t b, (chart t).center b ∈ Framed.relativeWindow (Cube D)
  /-- Every actual test is measurable, with Haar-null frontier. -/
  regular : ∀ (t : types) b, MeasurableSet ((chart t).code ⁻¹' {b}) ∧
    configurationLaw (productPositions (Cube D)) (Framed.speed t.val)
      (frontier ((chart t).code ⁻¹' {b})) = 0
  /-- Each signed direction action preserves the ideal bin masses. -/
  invariant : ∀ (t : types) j b,
    configurationLaw (productPositions (Cube D)) (Framed.speed t.val) ((chart t).code ⁻¹' {(chart t).perm j b}) =
    configurationLaw (productPositions (Cube D)) (Framed.speed t.val) ((chart t).code ⁻¹' {b})

/-- One common short scale works for every possible input catalog, even catalogs
arising from a different fan-in or an earlier stage in a physical epoch. -/
theorem exists_preparedBins {η : ℝ} (hη : 0 < η) :
    ∃ hMax > 0, ∀ h ∈ Ioc (0:ℝ) hMax, ∀ S : Finset (HyperbolicHost (Cube D)),
      Nonempty (PreparedBins D S h η) := by
  obtain ⟨hMax,hm,hbins⟩ := exists_binChart_subset (D := D) hη
  refine ⟨hMax,hm,?_⟩
  intro h hh S
  obtain ⟨V,hV,hcatalog⟩ := Catalog.finite_segments S.finite_toSet (2*h)
  let reserved : Catalog.SegmentType (Cube D) :=
    ⟨WithLp.toLp 2 (fun _ => UpperHalfPlane.I),PiLp.single 2 (fun _ => false) (1:ℂ),h,
      by rw [PiLp.norm_single,norm_one],hh.1⟩
  let V' := hV.toFinset.filter (fun t => t.radius ≤ h)
  let T := insert reserved V'
  have hshort (t) (ht : t ∈ T) : t.radius ≤ h := by
    rcases Finset.mem_insert.mp ht with he | he
    · subst t; exact le_rfl
    · exact (Finset.mem_filter.mp he).2
  let c₀ : HyperbolicHost (Cube D) := WithLp.toLp 2
    (fun _ => gammaSL 1 (toBaseTile UpperHalfPlane.I) • UpperHalfPlane.I)
  have hc₀ : c₀ ∈ Framed.relativeWindow (Cube D) := fun _ => toBaseTile_mem UpperHalfPlane.I
  have test (t : T) := hbins t.val.radius ⟨t.val.positive,(hshort t.val t.property).trans hh.2⟩
    (productPositions (Cube D)) (Framed.speed t.val) (Framed.window (Cube D)) Framed.window_compact
    (Framed.relativeWindow (Cube D)) Framed.relativeWindow_subset c₀ t.val.direction t.val.unit
  choose charts spec using test
  refine ⟨⟨T,Finset.insert_nonempty _ _,hshort,?_,charts,?_,fun t => (spec t).2.1,fun t => (spec t).2.2⟩⟩
  swap
  · intro t b
    rcases (spec t).1 b with hm | he
    · exact hm
    · simpa only [he] using hc₀
  intro d x y hx hy hne hxy
  obtain ⟨t,ht,hr⟩ := hcatalog d x y hx hy hne hxy
  have he := hr.choose_spec.2.2
  rw [t.dist_ends] at he
  exact ⟨t,Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hV.mem_toFinset.mpr ht,by linarith⟩),hr⟩

variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

/-- The positive minimum length used to bound the midpoint bit concentration exists
also when the prepared catalog is empty. -/
theorem PreparedBins.exists_minLength : ∃ δ > 0, ∀ t : B.types, δ ≤ 2*t.val.radius := by
  by_cases hn : Nonempty B.types
  · let U := B.types.image (fun t => 2*t.radius)
    have hu : U.Nonempty := (show B.types.Nonempty from ⟨hn.some.val,hn.some.property⟩).image _
    refine ⟨U.min' hu,?_,fun t => Finset.min'_le _ _ (Finset.mem_image_of_mem _ t.property)⟩
    obtain ⟨t,_,he⟩ := Finset.mem_image.mp (U.min'_mem hu)
    rw [←he]; linarith [t.positive]
  · exact ⟨1,zero_lt_one,fun t => (hn ⟨t⟩).elim⟩

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochMotionEnergy.lean
section

/-!
# Concentration of physical wire midpoints under one sampled pack motion

The move acts on the entire set of midpoints. Its tile fibers are uniformly
bounded by the covering degree and local path lifting. The simultaneous
factor permutation and deck posttranslation are included in the estimate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Framed

open Cover Cover.Frame Epoch Hecke Finset
open scoped Classical

variable {I E : Type} [Fintype I] [Fintype E]

/-- Moving a distribution of records across a bijective renaming of tiles
preserves its concentration exactly. -/
theorem relabel_tile_concentration {S T : Type*} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    (e : S ≃ T) (a : E → S) (w : E → ℝ) :
    tileConcentration (tileMass (fun i => e (a i)) w) = tileConcentration (tileMass a w) := by
  classical
  have he (s : S) : tileMass (fun i => e (a i)) w (e s) = tileMass a w s := by simp [tileMass]
  unfold tileConcentration binEnergy
  rw [← Fintype.card_congr e, ← e.sum_comp (fun t => (tileMass (fun i => e (a i)) w t)^2)]
  simp_rw [he]

set_option maxHeartbeats 1200000 in
/-- Midpoint tile concentration of any single sampled motion, including its
component permutation and integral deck shifts. The multiplier depends on
the word depth and dimension, uniformly over all cover levels and inputs. -/
theorem sampleMove_nearby_tile_concentration (ρ : ℝ) (n : ℕ) :
    ∃ N : ℕ, ∀ d (s : PackSample (lattice 1) elliptic I (d+2) n)
      {E : Type} [Fintype E] (measured mid : E → SurfaceHost I (d+2+2*n)) (w : E → ℝ),
      (∀ i, 0 ≤ w i) → (∀ i, dist (measured i) (mid i) ≤ ρ) →
      tileConcentration (tileMass (fun i => productTileName (d+1) (sampleMove s (mid i))) w) ≤
        (N : ℝ) * tileConcentration (tileMass (fun i k => addressAt (d+2+2*n) (by omega) (measured i k)) w) := by
  classical
  obtain ⟨N,hN⟩ := rounding_load_bounds ρ n (Fintype.card I)
  refine ⟨N,?_⟩
  intro d s E _ measured mid w hw hdist
  let ι := (Fintype.equivFin I).symm
  let j := ι.trans s.1
  let before (i : E) (k : I) := addressAt (d+2+2*n) (by omega) (measured i k)
  let after (i : E) := productTileName (d+1) (sampleMove s (mid i))
  let center (i : E) (k : Fin (Fintype.card I)) := measured i (j k)
  let out := ι.symm.arrowCongr (Equiv.refl (Deck (d+2)))
  let inp := j.symm.arrowCongr (Equiv.refl (Deck (d+2+2*n)))
  let g (k : Fin (Fintype.card I)) := gammaSL 1 (s.2.2 (ι k)).out * wordMatrix s.2.1 (ι k)
  have hg (k) : Clears (g k) n := sample_clears s (ι k)
  have H := (hN d g hg w (fun z : E × Unit => w z.1) hw (fun z => ⟨hw z.1,le_rfl⟩)
    center (fun z k => mid z.1 (j k)) (fun z k => (PiLp.dist_apply_le _ _ (j k)).trans (hdist z.1))).2
  have H' : tileConcentration (tileMass (fun z : E × Unit => out (after z.1)) (fun z => w z.1)) ≤
      (N:ℝ) * Fintype.card Unit * tileConcentration (tileMass (fun i => inp (before i)) w) := H
  have hunit : tileMass (fun z : E × Unit => out (after z.1)) (fun z => w z.1) = tileMass (fun i => out (after i)) w := by
    funext t
    simp [tileMass,Fintype.sum_prod_type]
  rw [hunit] at H'
  calc
    _ = tileConcentration (tileMass (fun i => out (after i)) w) := (relabel_tile_concentration out after w).symm
    _ ≤ (N:ℝ) * Fintype.card Unit * tileConcentration (tileMass (fun i => inp (before i)) w) := H'
    _ = (N:ℝ) * tileConcentration (tileMass before w) := by
      simp only [Fintype.card_unique,Nat.cast_one,mul_one]
      exact congrArg ((N:ℝ) * ·) (relabel_tile_concentration inp before w)

/-- In particular this controls the concentration of the very same chosen
source midpoint before and after its pack motion. -/
theorem sampleMove_tile_concentration (n : ℕ) :
    ∃ N : ℕ, ∀ d (s : PackSample (lattice 1) elliptic I (d+2) n)
      {E : Type} [Fintype E] (mid : E → SurfaceHost I (d+2+2*n)) (w : E → ℝ), (∀ i, 0 ≤ w i) →
      tileConcentration (tileMass (fun i => productTileName (d+1) (sampleMove s (mid i))) w) ≤
        (N : ℝ) * tileConcentration (tileMass (fun i k => addressAt (d+2+2*n) (by omega) (mid i k)) w) := by
  obtain ⟨N,hN⟩ := sampleMove_nearby_tile_concentration (I := I) 0 n
  exact ⟨N,fun d s _ _ mid w hw => hN d s mid mid w hw (fun i => by simp)⟩

end Shortening.Framed

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPreparedLabels.lean
section

/-!
# Actual catalog labels, moved cable placement and mean coverage

Every positive short charged cable with endpoints in the current finite
relative site catalog has a common lift of its two endpoints. A single
sample moves all sites of each original pack. On sufficiently deep levels
the canonical charts then fit the physical sorted slots, and their sampled
bin means cover at least half the actual combined charged length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions CombiningStep Set Filter
open scoped Classical Topology

variable {D : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable (B : PreparedBins D S h η) {copies d n : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
variable (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
variable (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) d)

/-- The ordered relative segment and the integral tile lift of every actual active cable. -/
structure Labels where
  /-- The public index of the relative segment. -/
  kind : Active input active → B.types
  /-- One jointly chosen tile lift for both endpoints. -/
  lift : Active input active → Cube D → gamma 1
  src : ∀ w : Active input active, productProjection _ (translatePoint (lift w) (kind w).val.ends.1) =
    sites w.1 ((input w.1).layout.src w.2.val)
  dst : ∀ w : Active input active, productProjection _ (translatePoint (lift w) (kind w).val.ends.2) =
    sites w.1 ((input w.1).layout.dst w.2.val)
  length : ∀ w : Active input active,
    dist (sites w.1 ((input w.1).layout.src w.2.val)) (sites w.1 ((input w.1).layout.dst w.2.val)) =
      2*(kind w).val.radius

/-- The geometric catalog applies to every actual input pack in a combining step. -/
theorem exists_labels (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+1))
    (hc : ∀ i v, Catalog.relative d (sites i v) ∈ S)
    (hn : ∀ w : Active input active, sites w.1 ((input w.1).layout.src w.2.val) ≠
      sites w.1 ((input w.1).layout.dst w.2.val))
    (hs : ∀ w : Active input active, dist (sites w.1 ((input w.1).layout.src w.2.val))
      (sites w.1 ((input w.1).layout.dst w.2.val)) ≤ 2*h) : Nonempty (Labels B input active sites) := by
  have H (w : Active input active) := B.represents d _ _ (hc w.1 _) (hc w.1 _) (hn w) (hs w)
  choose t ht b hb using H
  exact ⟨⟨fun w => ⟨t w,ht w⟩, b,fun w => (hb w).1,fun w => (hb w).2.1,
    fun w => (hb w).2.2.symm.trans (t w).dist_ends⟩⟩

/-- The absolute address of a charted relative midpoint is its selected tile even on a seam. -/
theorem tileProject_address (t : Cube D → Deck (d+1)) (c : HyperbolicHost (Cube D))
    (hc : c ∈ relativeWindow (Cube D)) : productTileName d (tileProject t c) = t := by
  funext i
  change ((toBaseTile (gammaSL 1 (deckRep t i) • c i))⁻¹ : Deck (d+1)) = t i
  have he : toBaseTile (c i) = 1 := (existsUnique_mem_planeTile 0 (c i)).unique (toBaseTile_mem _)
    (by simpa using hc i)
  rw [toBaseTile_smul,he,one_mul,QuotientGroup.mk_inv,inv_inv]
  exact QuotientGroup.out_eq' _

/-- One test chart, indexed by the full relative type and its direction bin. -/
abbrev Bin := Σ t : B.types, Fin (B.chart t).bins

/-- Old segment length at each relative type. -/
def length (t : B.types) := 2*t.val.radius

/-- The tag function underlying the actual finite sample distribution. -/
noncomputable def tag (kind : Active input active → B.types) (b : Active input active → Cube D → gamma 1) :=
  sampledBin (depth := d) (n := n) input active
    (fun w => speed (kind w).val) (fun w x => (⟨kind w,(B.chart (kind w)).code x⟩ : B.Bin))
    (fun w => sourceFrame (kind w).val (b w)) (fun w => movedCarry (kind w).val (b w))

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochSampleVariance.lean
section

/-!
# The variance radius of the actual sampled bin counts

Splitting a tile count by relative direction, length and speed can only
decrease the sum of its squares. The absolute tile part of every sampled
active wire address equals the tile of its physically moved midpoint.
Thus the single-pack radius required by (6.2) is bounded by its old
midpoint concentration times the fixed motion-fiber constant.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Cover Cover.Frame Epoch Framed Hecke Packing PackMotions SeedIntervals Finset
open scoped Classical BorderVNP.Epoch.Cube


variable {D : ℕ} {P : Type} {bits : P → ℕ}

private theorem refined_tile_energy {T B : Type} [Fintype T] [DecidableEq T] [Fintype B]
    (N : Network D P bits) (mask : N.Edge → Bool) (tag : N.Edge → Option (T × B))
    (loc : {x : N.Edge // mask x = true} → T) (hm : ∀ x, (tag x).isSome = mask x)
    (ht : ∀ x : {x : N.Edge // mask x = true}, ∀ a, tag x.val = some a → loc x = a.1) :
    binEnergy (fun a => (count N tag a : ℝ)) ≤ binEnergy (tileMass loc (fun x => (N.width x.val : ℝ))) := by
  classical
  let f (t : T) (b : B) := (count N tag (t,b) : ℝ)
  have row (t : T) : (∑ b, f t b) = tileMass loc (fun x => (N.width x.val : ℝ)) t := by
    simp only [f,count_eq_sum,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
    rw [sum_comm]
    let g (x : N.Edge) := ∑ b : B, if tag x = some (t,b) then (N.width x : ℝ) else 0
    change ∑ x, g x = _
    rw [← Fintype.sum_subtype_add_sum_subtype (fun x => mask x = true) g]
    have hz : (∑ x : {x : N.Edge // ¬mask x = true}, g x.val) = 0 := by
      apply sum_eq_zero
      intro x _
      have hn : tag x.val = none := by
        cases he : tag x.val with
        | none => rfl
        | some a => exact False.elim (x.property ((hm x.val).symm.trans (by simp [he])))
      simp [g,hn]
    rw [hz,add_zero]
    apply sum_congr rfl
    intro x _
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp ((hm x.val).trans x.property)
    rcases a with ⟨t',b'⟩
    by_cases h : t' = t <;> simp [g,ha,ht x _ ha,h]
  have hrow (t : T) : (∑ b, f t b ^ 2) ≤ (tileMass loc (fun x => (N.width x.val : ℝ)) t)^2 := by
    rw [← row,pow_two,sum_mul]
    apply sum_le_sum
    intro b _
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (single_le_sum (f := f t) (fun _ _ => Nat.cast_nonneg _) (mem_univ b))
      (Nat.cast_nonneg _)
  unfold binEnergy
  rw [Fintype.sum_prod_type]
  exact sum_le_sum fun t _ => hrow t

variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) {copies d n : ℕ} {K : Type*}
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (kind : Active input active → B.types) (lift : Active input active → Cube D → gamma 1)

/-- The particular midpoint carried by a catalogued active wire, in its source
quotient. Translating the whole lifted geodesic by the wire's common tile lift
preserves its midpoint and both oriented endpoints. -/
noncomputable def labelMidpoint (w : Active input active) : SurfaceHost (Cube D) d :=
  productProjection _ (translatePoint (lift w) (kind w).val.center)

private theorem shift_line_zero {I : Type*} (x : HyperbolicHost I) (v : PiLp 2 (fun _ : I => ℂ)) :
    shiftTo x (productLine v 0) = x := by
  refine (congrArg (shiftTo x) ?_).trans (shiftTo_chart_zero x)
  ext1 i
  change tangentLine (unitDirection (v i)) (0 * ‖v i‖) = tangentChart 0
  simp [tangentLine]

/-- The absolute component of the actual finite sample bin is exactly the
tile name of the moved midpoint, including for a center on a seam. -/
theorem sample_midpoint_tile (w : Active input active)
    (s : PackSample (lattice 1) elliptic (Cube D) (d+2) n) :
    productTileName (d+1) (sampleMove s (labelMidpoint (d := d+2+2*n) B input active kind lift w)) =
      shiftedAddress s.2.2 (movedCarry (kind w).val (lift w) s.1 s.2.1) := by
  let t := shiftedAddress s.2.2 (movedCarry (kind w).val (lift w) s.1 s.2.1)
  let conf := configuration (kind w).val (lift w) s.1 s.2.1
  have H := projects_line (kind w).val (lift w) s 0
  change sampleMove s (productProjection _ (translatePoint (lift w)
    (shiftTo (kind w).val.center (productLine (kind w).val.direction 0)))) =
    tileProject t (shiftTo conf.1 (productLine conf.2 0)) at H
  rw [shift_line_zero,shift_line_zero] at H
  exact (congrArg (productTileName (d+1)) H).trans
    (tileProject_address t conf.1 (configuration_center (kind w).val (lift w) s.1 s.2.1))

set_option maxHeartbeats 1200000 in
/-- Relative-bin counts refine the physical moved midpoint tile counts. -/
theorem tag_refines_midpoints (i : Fin copies) (s : PackSample (lattice 1) elliptic (Cube D) (d+2) n) :
    binEnergy (fun a => (count (input i).layout (B.tag (d := d+2) (n := n) input active kind lift i s) a : ℝ)) ≤
    binEnergy (tileMass (fun x : {x : (input i).layout.Edge // active i x = true} =>
      productTileName (d+1) (sampleMove s (labelMidpoint (d := d+2+2*n) B input active kind lift ⟨i,x⟩)))
      (fun x => ((input i).layout.width x.val : ℝ))) := by
  classical
  let E := {x : (input i).layout.Edge // active i x = true}
  let mid (x : E) := labelMidpoint (d := d+2+2*n) B input active kind lift ⟨i,x⟩
  let loc (x : E) := productTileName (d+1) (sampleMove s (mid x))
  let w (x : E) := ((input i).layout.width x.val : ℝ)
  let tag := B.tag (d := d+2) (n := n) input active kind lift i s
  have hm (x) : (tag x).isSome = active i x := by
    by_cases hx : active i x = true
    · simp [tag,PreparedBins.tag,sampledBin,hx]
    · simp [tag,PreparedBins.tag,sampledBin,Bool.eq_false_iff.mpr hx]
  have ht (x : E) (a) (ha : tag x.val = some a) : loc x = a.1 := by
    have hs := sample_midpoint_tile (d := d) (n := n) B input active kind lift ⟨i,x⟩ s
    have he := Option.some.inj (by simpa [tag,PreparedBins.tag,sampledBin,x.property] using ha)
    exact hs.trans (congrArg Prod.fst he)
  exact refined_tile_energy (input i).layout (active i) tag loc hm ht

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPreparedPlacement.lean
section

/-!
# Mean coverage of the actual physically fitted parallel pack

The preparation controls every sufficiently deep cover and every whole-pack
sample. Physical slots are classified with exactly the same bins whose
finite-sample means enter the first quantitative shortening estimate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions CombiningStep Set Filter
open scoped Classical Topology BorderVNP.Epoch.Cube

variable {D : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable (B : PreparedBins D S h η) {copies d n : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
variable (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
variable (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) d)

variable [NeZero D]

set_option maxHeartbeats 900000 in
/-- A word cutoff is chosen for the prepared catalog and a depth cutoff for the short
scale. For every finite input at these levels, the exact sampled-bin partition gives
a fitted physical placement and half coverage by the true mean, simultaneously for
all whole-pack samples. -/
theorem eventually_fitted {ν : ℝ} (hh : 0 ≤ h) (hη : η ≤ ν/4) :
    ∀ᶠ n in atTop, ∃ l, ∀ d ≥ l, ∀ {copies m : ℕ} {P : Type} {bits : P → ℕ}
      (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
      (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) ((d+1)+2*n))
      (L : Labels B input active sites) (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (d+1) n),
      let mb := B.tag (d := d+1) (n := n) input active L.kind L.lift
      let bin := jointBin input mb ω
      let perm := CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart (T := Cube D → Deck (d+1))
      ∃ g : Placement (m := m) (parallelPacks input) bin perm (Cube D) (SurfaceHost (Cube D) (d+1)),
        g.old = movedOld input ω sites ∧
        g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart ∧
        g.project = (fun a => tileProject a.1) ∧
        g.fits (parallelPacks input) bin perm (fun _ => true) h ν ∧
        (g.input (parallelPacks input) bin perm / copies) / 2 ≤ matchedLength perm (fun a => 2*(g.chart a).radius)
          (binMean input mb (sampleProb (d+1) n)) := by
  have mix := eventually_catalog_half (D := D) (I := Cube D) (fun t : B.types => speed t.val)
    B.length (fun t => (B.chart t).code) (fun t => (B.chart t).perm) (fun t b => (B.regular t b).1)
    (fun t b => (B.regular t b).2) B.invariant (fun t => mul_nonneg (by norm_num) t.val.positive.le)
  obtain ⟨l,hl⟩ := eventually_length (I := Cube D) (2*h) (by linarith)
  obtain ⟨lR,hR⟩ := parallel_realizes (D := D) (K := K) (S := B.types) (2*h) (by linarith)
  filter_upwards [mix] with n hn
  refine ⟨max l lR,?_⟩
  intro d hd copies m P bits input active sites L ω mb bin perm
  let r := fun t : B.types => t.val.radius
  let shape := fun w : Active input active => (L.kind w).val
  let data := parallelData input active L.kind shape L.lift ω
  let old := movedOld input ω sites
  let p := parallelPacks input
  have hs (w : Active input active) : productProjection _ (translatePoint (L.lift w) (shape w).ends.1) =
      sites w.1 ((input w.1).layout.src w.2.val) := by
    exact L.src w
  have ht (w : Active input active) : productProjection _ (translatePoint (L.lift w) (shape w).ends.2) =
      sites w.1 ((input w.1).layout.dst w.2.val) := by
    exact L.dst w
  have short (w : Active input active) : 2*(shape w).radius ≤ 2*h :=
    mul_le_mul_of_nonneg_left (B.short _ (L.kind w).property) (by norm_num)
  have lens (w : Active input active) (s : PackSample (lattice 1) elliptic (Cube D) (d+1) n) :
      dist (sampleMove s (sites w.1 ((input w.1).layout.src w.2.val)))
        (sampleMove s (sites w.1 ((input w.1).layout.dst w.2.val))) = B.length (L.kind w) := by
    rw [←hs w,←ht w]
    exact hl (d+1) (by omega) n _ _ _ (short w)
  have re := hR (d+1) (by omega) n copies input active L.kind shape L.lift ω r sites (fun _ => rfl) short hs ht
  have hbin : CanonicalPlacement.bin r B.chart p data = bin :=
    parallel_bin input active L.kind shape L.lift ω r B.chart
  have fitted := CanonicalPlacement.exists_placement (m := m) r B.chart p data old tileProject
    tileProject_nonexpanding re (fun t => ⟨t.val.positive.le,B.short _ t.property⟩) hη
  rw [hbin] at fitted
  obtain ⟨g,hg,hc,hp,hfit⟩ := fitted
  refine ⟨g,hg,hc,hp,hfit,?_⟩
  have he := hn input active L.kind (d+1) (fun w => sourceFrame (shape w) (L.lift w))
    (fun w => movedCarry (shape w) (L.lift w)) (fun i s v => sampleMove s (sites i v)) ω lens
  let mean := binMean input mb (sampleProb (d+1) n)
  let leng : (Cube D → Deck (d+1)) × B.Bin → ℝ := catalogLength B.length (d+1)
  change chargedLength p.layout old (fun c => (bin c).isSome) / copies / 2 ≤ matchedLength perm leng mean at he
  have leftEq : g.input p bin perm = chargedLength p.layout old (fun c => (bin c).isSome) :=
    congrArg (fun place => chargedLength p.layout place (fun c => (bin c).isSome)) hg
  have rightEq : (fun a => 2*(g.chart a).radius) = leng :=
    congrArg (fun chart : (Cube D → Deck (d+1)) × B.Bin → SeedChart (Cube D) D =>
      fun a => 2*(chart a).radius) hc
  exact (congrArg (fun x : ℝ => x / copies / 2) leftEq).le.trans
    (he.trans_eq (congrArg (fun f => matchedLength perm f mean) rightEq.symm))

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPreparedMidpoints.lean
section

/-!
# Midpoint addresses for the actual prepared placements

The midpoint of a classified cable is the projection of its sampled chart
center in its own tile. The fitted placement preserves its endpoint distance,
so projection gives the required bound by half its true length. The same
tie-resolved tile test identifies the centers of the replacement seeds.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions CombiningStep Set
open scoped Classical

variable {D : ℕ} [NeZero D] {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η) {copies d n m : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) ((d+1)+2*n))
    (L : Labels B input active sites)
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (d+1) n)

omit [NeZero D] in
private theorem dist_center_src {c : HyperbolicHost (Cube D)} {v : Direction D ℂ} {r : ℝ}
    (hv : ‖v‖ = 1) (hr : 0 ≤ r) : dist c (endpoint c v r true) = r := by
  have hz : productLine (-v) 0 = productChart 0 := by
    ext1 i
    change tangentLine _ (0 * _) = tangentChart 0
    simp [tangentLine]
  calc
    _ = dist (shiftTo c (productLine (-v) 0)) (shiftTo c (productLine (-v) r)) := by
      rw [hz,shiftTo_chart_zero]; rfl
    _ = r := by rw [(shiftTo_isometry c).dist_eq,dist_productLine,zero_sub,abs_neg,abs_of_nonneg hr,norm_neg,hv,mul_one]

/-- The midpoint and address hypotheses of the two physical epoch bounds hold for
every sampled placement, with the same midpoint for its record and concentration counts. -/
theorem physical_midpoints :
    let mb := B.tag (d := d+1) (n := n) input active L.kind L.lift
    let bin := jointBin input mb ω
    let p := parallelPacks input
    let perm := CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart (T := Cube D → Deck (d+1))
    ∀ (g : Placement (m := m) p bin perm (Cube D) (SurfaceHost (Cube D) (d+1))),
      g.old = movedOld input ω sites →
      g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart →
      g.project = (fun a => tileProject a.1) →
      ∃ (oldMid : p.layout.Edge → SurfaceHost (Cube D) (d+1))
        (addr : p.layout.Edge → (Cube D → Deck (d+1)) × B.Bin),
        (∀ c a, bin c = some a → addr c = a ∧ a.1 = productTileName d (oldMid c) ∧
          dist (oldMid c) (g.old (p.layout.src c)) ≤ dist (g.old (p.layout.src c)) (g.old (p.layout.dst c))/2) ∧
        ∀ a, (perm 0 a).1 = productTileName d (g.project a (g.chart a).center) := by
  intro mb bin p perm g hold hchart hproject
  let shape := fun w : Active input active => (L.kind w).val
  let data := parallelData input active L.kind shape L.lift ω
  let r := fun t : B.types => t.val.radius
  have hbins : CanonicalPlacement.bin r B.chart p data = bin :=
    parallel_bin input active L.kind shape L.lift ω r B.chart
  let mid := fun c : p.layout.Edge => match data c with
    | some y => tileProject y.tile y.center
    | none => surfaceMidpoint (g.old (p.layout.src c)) (g.old (p.layout.dst c))
  let reserve : B.types := ⟨B.nonempty.choose,B.nonempty.choose_spec⟩
  let fallback : B.Bin := ⟨reserve,(B.chart reserve).code (reserve.val.center,reserve.val.direction)⟩
  let addr := fun c : p.layout.Edge => (bin c).getD (productTileName d (mid c),fallback)
  refine ⟨mid,addr,?_,?_⟩
  · intro c a ha
    refine ⟨by simp [addr,ha],?_⟩
    have he := congrFun hbins c
    rw [ha] at he
    change (data c).map (CanonicalPlacement.address r B.chart) = some a at he
    cases hd : data c with
    | none => simp [hd] at he
    | some y =>
      have hy : CanonicalPlacement.address r B.chart y = a := Option.some.inj (by simpa [hd] using he)
      subst a
      have hm : mid c = tileProject y.tile y.center := by simp [mid,hd]
      rw [hm]
      refine ⟨(tileProject_address y.tile y.center y.mem).symm,?_⟩
      have hs : tileProject y.tile (endpoint y.center y.direction (r y.kind) true) = g.old (p.layout.src c) := by
        by_cases hc : active c.1 c.2
        · let w : Active input active := ⟨c.1,c.2,hc⟩
          have hey : record (shape w) (L.kind w) (L.lift w) (ω c.1) = y :=
            Option.some.inj (by simpa [data,parallelData,hc,w] using hd)
          subst y
          rw [hold]
          have hproj := projects (shape w) (L.kind w) (L.lift w) (ω c.1) true
          simp only [ite_true] at hproj
          rw [L.src w] at hproj
          exact hproj
        · simp [data,parallelData,hc] at hd
      rw [g.bin_length _ _ ha,hchart,← hs]
      calc
        _ ≤ dist y.center (endpoint y.center y.direction (r y.kind) true) := tileProject_nonexpanding _ _ _
        _ = r y.kind := dist_center_src y.norm y.kind.val.positive.le
        _ = _ := by change r y.kind = 2*r y.kind/2; ring
  · intro a
    rw [hproject,hchart]
    exact (tileProject_address a.1 _ (B.relative a.2.1 a.2.2)).symm

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenFramedPublicPlacement.lean
section

/-!
# The sampled canonical placements implement the finite iteration pattern

The motion table is indexed by the permutation and Hecke words. The seed
table is indexed by the relative class and its bin. Neither table depends
on the output level, the number of input records, or the deck post-shift.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Framed

open Cover BorderVNP.Cover.Frame Hecke Epoch Crossing Packing PackMotions CombiningStep
open scoped Classical

variable {D n : ℕ} {S : Type} [Fintype S] (r : S → ℝ) {η : ℝ}
    (C : ∀ s, BinChart D (relativeWindow (Cube D)) (r s) η)

/-- Finite public pattern for one round of actual frame and canonical-bin motions. -/
noncomputable def publicPattern (n : ℕ) : Catalog.Pattern (Cube D) D := by
  let e := Fintype.equivFin ((s : S) × Fin (C s).bins)
  exact samplePattern (Cube D) D n _ (fun k => (C (e.symm k).1).seed (e.symm k).2)

/-- The canonical public motion number of a permutation and its component words. -/
noncomputable def publicMoveCode (n : ℕ) :
    (Equiv.Perm (Cube D) × ProductSample (lattice 1) elliptic (Cube D) n) ≃ Fin (publicPattern r C n).moves :=
  sampleNames (Cube D) n

/-- The motion at this number acts by the selected sample’s permutation. -/
theorem publicMoveCode_perm (u : Equiv.Perm (Cube D) × ProductSample (lattice 1) elliptic (Cube D) n) :
    (publicPattern r C n).perm (publicMoveCode r C n u) = u.1 := by
  exact congrArg Prod.fst ((sampleNames (Cube D) n).symm_apply_apply u)

/-- Its component matrices are exactly the words used in the sampled histogram. -/
theorem publicMoveCode_matrix (u : Equiv.Perm (Cube D) × ProductSample (lattice 1) elliptic (Cube D) n) :
    (publicPattern r C n).matrix (publicMoveCode r C n u) = wordMatrix u.2 := by
  exact congrArg (fun v => wordMatrix v.2) ((sampleNames (Cube D) n).symm_apply_apply u)

/-- The relative public seed name, with the absolute deck name removed. -/
noncomputable def seedCode (n : ℕ) {T : Type} (a : CanonicalPlacement.Address r C T) :
    Fin (publicPattern r C n).bins := Fintype.equivFin _ a.2

/-- The enumerated chart table is the canonical seed at this actual bin. -/
theorem publicPattern_chart {T : Type} (a : CanonicalPlacement.Address r C T) :
    (publicPattern r C n).chart (seedCode r C n a) = CanonicalPlacement.chart r C a := by
  let e := Fintype.equivFin ((s : S) × Fin (C s).bins)
  change (C (e.symm (e a.2)).1).seed (e.symm (e a.2)).2 = (C a.2.1).seed a.2.2
  rw [e.symm_apply_apply]

variable {copies d m : ℕ} [NeZero D] {P : Type} {bits : P → ℕ} {K : Type*} [Field K]
    (input : Fin copies → Pack D P bits K)
    (data : (parallelPacks input).layout.Edge → Option
      (CanonicalPlacement.Segment (Cube D → Deck (d+1)) S (relativeWindow (Cube D))))
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+1+2*n))
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (d+1) n)

/-- Produce the public placement certificate needed by the catalog recursion, for any
physical placement built from the checked sampled sites and canonical seed projections. -/
noncomputable def publicPlacementForBin (bin : (parallelPacks input).layout.Edge →
    Option (CanonicalPlacement.Address r C (Cube D → Deck (d+1)))) (initial : Finset (HyperbolicHost (Cube D)))
    (lifts : ∀ i, (input i).layout.Site → HyperbolicHost (Cube D))
    (hlift : ∀ i v, productProjection (d+1+2*n) (lifts i v) = sites i v)
    (hcatalog : ∀ i v, Catalog.normalize (lifts i v) ∈ initial)
    (g : Placement (m := m) (parallelPacks input) bin
      (CanonicalPlacement.perm r C) (Cube D) (SurfaceHost (Cube D) (d+1)))
    (hold : g.old = movedOld input ω sites)
    (hchart : g.chart = CanonicalPlacement.chart r C)
    (hproject : g.project = fun a => tileProject a.1) :
    Catalog.PublicPlacement (publicPattern r C n) initial (parallelPacks input)
      bin (CanonicalPlacement.perm r C) d g := by
  exact
    { copyMotion := fun v => publicMoveCode r C n ((ω v.1).1,(ω v.1).2.1)
      oldLift := fun v => lifts v.1 v.2
      oldDeck := fun v => deckRep (ω v.1).2.2
      oldType := fun v => hcatalog v.1 v.2
      moved := fun v => by
        rw [hold]; change sampleMove (ω v.1) (sites v.1 v.2) = _
        rw [← hlift v.1 v.2]
        rw [publicMoveCode_perm,publicMoveCode_matrix]
        exact sampleMove_projection (ω v.1) (lifts v.1 v.2)
      code := seedCode r C n
      chartEq := fun a => hchart ▸ (publicPattern_chart r C a).symm
      deck := fun a => deckRep a.1
      projects := fun a z => by rw [hproject]; rfl }

/-- Produce the public placement certificate needed by the catalog recursion, for any
physical placement built from the checked sampled sites and canonical seed projections. -/
noncomputable def publicPlacement (initial : Finset (HyperbolicHost (Cube D)))
    (lifts : ∀ i, (input i).layout.Site → HyperbolicHost (Cube D))
    (hlift : ∀ i v, productProjection (d+1+2*n) (lifts i v) = sites i v)
    (hcatalog : ∀ i v, Catalog.normalize (lifts i v) ∈ initial)
    (g : Placement (m := m) (parallelPacks input) (CanonicalPlacement.bin r C (parallelPacks input) data)
      (CanonicalPlacement.perm r C) (Cube D) (SurfaceHost (Cube D) (d+1)))
    (hold : g.old = movedOld input ω sites)
    (hchart : g.chart = CanonicalPlacement.chart r C)
    (hproject : g.project = fun a => tileProject a.1) :
    Catalog.PublicPlacement (publicPattern r C n) initial (parallelPacks input)
      (CanonicalPlacement.bin r C (parallelPacks input) data) (CanonicalPlacement.perm r C) d g :=
  publicPlacementForBin r C input sites ω _ initial lifts hlift hcatalog g hold hchart hproject

/-- An actual quotient site always has a lift. -/
theorem exists_site_lift {I : Type*} (d : ℕ) (x : SurfaceHost I d) :
    ∃ z : HyperbolicHost I, productProjection d z = x := by
  let z : HyperbolicHost I := WithLp.toLp 2 fun i => (x i).out
  refine ⟨z,?_⟩
  ext1 i
  exact Quotient.out_eq (x i)

/-- An input site's relative membership supplies the lifted membership used by
`publicPlacement`, for a single simultaneous choice on all retained sites. -/
theorem exists_catalog_site_lifts {I V : Type*} (d : ℕ)
    (initial : Finset (HyperbolicHost I)) (x : V → SurfaceHost I (d+1))
    (h : ∀ v, Catalog.relative d (x v) ∈ initial) :
    ∃ z : V → HyperbolicHost I, (∀ v, productProjection (d+1) (z v) = x v) ∧
      ∀ v, Catalog.normalize (z v) ∈ initial := by
  choose z hz using fun v => exists_site_lift (d+1) (x v)
  exact ⟨z,hz,fun v => by rw [← Catalog.relative_projection d,hz]; exact h v⟩

end Shortening.Framed

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPreparedMean.lean
section

/-!
# The norm of the sampled bin mean for prepared segment types

Uniform post-translation divides the total active width equally among tiles.
The shortest prepared length then bounds this width by the normalized
charged length. The resulting multiplier is fixed before the cover level,
the fan-in and the sampled motions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions Set Filter
open scoped Classical Topology BorderVNP.Epoch.Cube

variable {D : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable (B : PreparedBins D S h η) {copies d n : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
variable (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
variable (kind : Active input active → B.types) (b : Active input active → Cube D → gamma 1)

/-- Each tagged relative classifier fiber is either a regular bin of its type
or the empty set when the two public type indices differ. -/
theorem measurable_catalogCode (t : B.types) (u : B.Bin) :
    MeasurableSet ((fun x => (⟨t,(B.chart t).code x⟩ : B.Bin)) ⁻¹' {u}) := by
  rcases u with ⟨u,b⟩
  by_cases he : t = u
  · subst u
    simpa only [Set.preimage,mem_singleton_iff,Sigma.mk.inj_iff,heq_eq_eq,true_and] using (B.regular t b).1
  · have hf : (fun x => (⟨t,(B.chart t).code x⟩ : B.Bin)) ⁻¹' {⟨u,b⟩} = ∅ := by
      ext x
      simp [Sigma.ext_iff,he]
    rw [hf]; exact MeasurableSet.empty

set_option maxHeartbeats 600000 in
/-- The true mean norm bound for the chosen whole-pack sample, directly in terms
of the charged length of the actual measured union of input sites. -/
theorem tag_mean_norm {δ : ℝ} (hδ : 0 < δ) (hmin : ∀ t : B.types, δ ≤ B.length t)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n))
    (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) d n)
    (hl : ∀ w : Active input active, ∀ s : PackSample (lattice 1) elliptic (Cube D) d n,
      dist (sampleMove s (sites w.1 ((input w.1).layout.src w.2.val)))
        (sampleMove s (sites w.1 ((input w.1).layout.dst w.2.val))) = B.length (kind w)) :
    let mb := B.tag (d := d) (n := n) input active kind b
    Real.sqrt (Fintype.card (Cube D → Deck d)) * Real.sqrt (binEnergy (binMean input mb (sampleProb d n))) ≤
      δ⁻¹ * (chargedLength (parallelPacks input).layout (movedOld input ω sites)
        (fun c => (jointBin input mb ω c).isSome) / copies) := by
  intro mb
  have H := sampledBinMean_norm_le_chargedLength (I := Cube D) (B := B.Bin) (depth := d) (n := n) (Q := SurfaceHost (Cube D) d) input active (fun w => speed (kind w).val)
    (fun w x => (⟨kind w,(B.chart (kind w)).code x⟩ : B.Bin))
    (fun w => sourceFrame (kind w).val (b w)) (fun w => movedCarry (kind w).val (b w))
    (fun w => B.measurable_catalogCode (kind w))
    (fun i s v => sampleMove s (sites i v)) ω (fun w => B.length (kind w)) hδ (fun w => hmin (kind w)) hl
  dsimp only [mb,tag,movedOld]
  rw [inv_mul_eq_div]
  exact H

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end
