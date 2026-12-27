-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.ShortenPublicRelative
import OAI.Computability.BorderVNP.ShortenPublicPopulationJoint
import OAI.Computability.BorderVNP.ShortenPublicPopulationMovedRows
import OAI.Computability.BorderVNP.PackedSewnFragmentPairSize
import OAI.Computability.BorderVNP.PackedResources
import OAI.Computability.BorderVNP.ShortenPackMotionMeanMeasure
import OAI.Computability.BorderVNP.PackedGridRepeat
import OAI.Computability.BorderVNP.ShortenPublicParallelNames
import OAI.Computability.BorderVNP.PackedHistoryRetainedFrame
import OAI.Computability.BorderVNP.ShortenEpochRoundClosure
import OAI.Computability.BorderVNP.PackedHistogram
import OAI.Computability.BorderVNP.CoverDeckPackRunData
import OAI.Computability.BorderVNP.ShortenPublicEndpoint
import OAI.Computability.BorderVNP.PackedHistogramWords
import OAI.Computability.BorderVNP.PackedInitialLayout

-- OAI/Computability/BorderVNP/ShortenPublicSegmentPhysical.lean
section

/-!
# Public reconstruction for a family of physically placed packs

Following stable endpoint names once yields all four inputs of the moved-row
histogram: exact positive charge, width, the selected oriented type and the
source tile. Padded cables read their own dummy site at both ends and are
inactive irrespective of their saved flag.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Cover.AddressCircuit Epoch Catalog Crossing Packing PreparedBins PackMotions
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D copies q V E k w d : ℕ} {Data : Type*} [Fintype Data]
variable {P : Type} {bits : P → ℕ} {K : Type*}
variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
variable (enum : Fin q ≃ Cube D)

/-- The positive part of the old geometric charge flag. -/
noncomputable def positiveMask {l : ℕ} (input : Fin copies → Pack D P bits K)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) l)
    (charged : ∀ i, (input i).layout.Edge → Bool) (i : Fin copies) (e : (input i).layout.Edge) : Bool :=
  charged i e && decide (sites i ((input i).layout.src e) ≠ sites i ((input i).layout.dst e))

/-- Width read from the cable record after the shared endpoint join. -/
def widthPin {T : Type*} (i : Fin E) (j : Fin w) : Classified Data T V E k w :=
  .inl (.inr (.inl (.inr (i,.inl j))))

/-- Tile of the joined source endpoint in the public factor ordering. -/
def sourcePin {T : Type*} {l : ℕ} (field : FieldBit (↥S) (Cube D) l → Data)
    (i : Fin E) (j : ProductSlots q l) : Classified Data T V E k w :=
  .inl (pairAt field i (true,.inr (enum j.1,j.2)))

/-- The geometric fields of a reconstructed batch, valid for all occupied
and reserved physical cable names in a common array. -/
structure PhysicalReads {l : ℕ} (hl : 0 < l) (field : FieldBit (↥S) (Cube D) l → Data)
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) l) (L : Labels B input active sites)
    (rows : (parallelPacks input).layout.Edge ↪ Fin E) (y : Classified Data (↥B.types) V E k w → Bool) : Prop where
  /-- The enable wire agrees with the physical positive charge. -/
  live : ∀ e, y (.inr (rows e,.inl ())) = active e.1 e.2
  /-- An unused padded row has zero charge. -/
  empty : ∀ u, u ∉ Set.range rows → y (.inr (u,.inl ())) = false
  /-- The stored width is the old cable width. -/
  widths : ∀ z : Active input active, ParseBatchSort.value (y ∘ widthPin (rows ⟨z.1,z.2.val⟩)) =
    (input z.1).layout.width z.2.val
  /-- The chosen type belongs to the same joint geometric lift used in the shortening step. -/
  kinds : ∀ z : Active input active, (fun t => y (.inr (rows ⟨z.1,z.2.val⟩,.inr t))) = fun t => decide (t=L.kind z)
  /-- The true source tile of the occupied cable is forwarded in its canonical wire encoding. -/
  sources : ∀ z : Active input active, y ∘ sourcePin enum field (rows ⟨z.1,z.2.val⟩) = productWires l
    (fun j => addressAt l hl ((sites z.1 ((input z.1).layout.src z.2.val)) (enum j)))

set_option maxHeartbeats 1200000 in
/-- The circuit precedes the choice of physical inputs, layout, field coefficients,
charged subset, placement, and cable widths. The linear number of padded rows is
multiplied only by the per-row table cost and the shared join's polylog overhead. -/
theorem physical_batch (field : FieldBit (↥S) (Cube D) (d+1) → Data)
    {f : Frame (Bool × FieldBit (↥S) (Cube D) (d+1)) B.types} (row : TypeRow B d f) (fit : V ≤ 2^k) :
    ∃ g : Frame (Raw Data V E k w) (Classified Data (↥B.types) V E k w),
      g.size ≤ 300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+k+Fintype.card Data+1)^3 +
        (1+E*(f.size+2*Fintype.card B.types+3)) ∧
      ∀ {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
        (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+1))
        (valid : ∀ i v, relative d (sites i v) ∈ S) (charged : ∀ i, (input i).layout.Edge → Bool)
        (site : (parallelPacks input).layout.Site ↪ Fin V) (rows : (parallelPacks input).layout.Edge ↪ Fin E)
        (dummy : Fin E → (parallelPacks input).layout.Site) (x : Raw Data V E k w → Bool),
        PublicEndpoints.Represents (parallelPacks input).layout site rows dummy (x ∘ Sum.inr) →
        (∀ (v : (parallelPacks input).layout.Site) j, x (.inr (.inl (site v,field j))) =
          siteBits (sites v.1 v.2) (valid _ _) j) →
        (∀ e : (parallelPacks input).layout.Edge, x (.inl (rows e)) = charged e.1 e.2) →
        (∀ i e, charged i e = true → dist (sites i ((input i).layout.src e))
          (sites i ((input i).layout.dst e)) ≤ 2*h) →
        let active := positiveMask input sites charged
        ∃ L : Labels B input active sites, PhysicalReads B enum (Nat.zero_lt_succ d) field input active sites L rows
          (g.eval x) := by
  obtain ⟨g,gs,read⟩ := batch_frames (w := w) (E := E) field f fit
  refine ⟨g,gs,?_⟩
  intro copies P bits K input sites valid charged site rows dummy x names payload mask short active
  let N := (parallelPacks input).layout
  let pos (v : N.Site) := sites v.1 v.2
  let hc (v : N.Site) := valid v.1 v.2
  let y := (expand Data w fit).eval x
  have hh := read x
  have occupied (e : N.Edge) : y ∘ pairAt field (rows e) = cableBits input sites valid e.1 e.2 :=
    expanded_occupied N site rows dummy pos hc field x fit names payload e
  have empty (i : Fin E) (hi : i ∉ Set.range rows) :
      y ∘ pairAt field i = endpointBits (pos (dummy (Names.rowSlot i))) (pos (dummy (Names.rowSlot i))) (hc _) (hc _) :=
    expanded_unused N site rows dummy pos hc field x fit names payload i hi
  have test (z : Active input active) := z.2.property
  simp only [active,positiveMask,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨L,tags⟩ := labels_of_typeRow B input active sites valid row (fun z => (test z).2)
    (fun z => short _ _ (test z).1)
  refine ⟨L,?_,?_,?_,?_,?_⟩
  · intro e
    rw [hh.2,occupied e,mask e]
    apply Bool.eq_iff_iff.mpr
    rw [markRow_enabled]
    constructor
    · rintro ⟨ch,t,ht⟩
      have hn : sites e.1 ((input e.1).layout.src e.2) ≠ sites e.1 ((input e.1).layout.dst e.2) := by
        intro he
        have hz : f.eval (cableBits input sites valid e.1 e.2) = fun _ => false := by
          have zero (a b : SurfaceHost (Cube D) (d+1)) (ha : relative d a ∈ S) (hb : relative d b ∈ S)
              (eq : a=b) : f.eval (endpointBits a b ha hb) = fun _ => false := by
            subst b
            exact row.1 _ _
          exact zero _ _ _ _ he
        simp [hz] at ht
      simp [active,positiveMask,ch,hn]
    · intro ha
      let z : Active input active := ⟨e.1,e.2,ha⟩
      refine ⟨(test z).1,L.kind z,?_⟩
      exact (congrFun (tags z) (L.kind z)).trans (by simp)
  · intro u hu
    rw [hh.2,empty u hu]
    apply Bool.eq_false_iff.mpr
    intro hLive
    obtain ⟨_,t,ht⟩ := (markRow_enabled _ _ _).mp hLive
    simp [row.1] at ht
  · intro z
    let e : N.Edge := ⟨z.1,z.2.val⟩
    have hj := PublicEndpoints.join_occupied N site rows dummy fit names e
    have hw (j : Fin w) : g.eval x (widthPin (rows e) j) =
        (PublicEndpoints.join Data w fit).eval (x ∘ Sum.inr) (.inl (.inr (rows e,.inl j))) :=
      (hh.1 _).trans (expand_join fit x _)
    exact (congrArg ParseBatchSort.value (funext hw)).trans hj.2.2
  · intro z
    let e : N.Edge := ⟨z.1,z.2.val⟩
    funext t
    exact ((hh.2 (rows e) (.inr t)).trans (markRow_tag f _ _ t)).trans
      ((congrFun (congrArg f.eval (occupied e)) t).trans (congrFun (tags z) t))
  · intro z
    let e : N.Edge := ⟨z.1,z.2.val⟩
    funext j
    exact (hh.1 _).trans (congrFun (occupied e) (true,.inr (enum j.1,j.2)))

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicSegmentStage.lean
section

/-!
# Depth-uniform reconstruction of the geometric histogram input

The circuit first receives ordinary stable site/cable arrays. Its outputs
can feed every candidate histogram before the selector, and the chosen-motion
histogram after the selector, by wiring the shared per-pack motion bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Cover.AddressCircuit Epoch Catalog Crossing Packing PreparedBins PackMotions PublicPopulation
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q V E k w copies l n d : ℕ} {Data M : Type*}
variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
variable (enum : Fin q ≃ Cube D)

/-- Catalogued relative point at an arbitrary positive depth. -/
noncomputable def relativeAt {I : Type*} : (z : ℕ) → 0 < z → SurfaceHost I z → HyperbolicHost I
  | 0, h, _ => False.elim (Nat.lt_irrefl 0 h)
  | z+1, _, x => relative z x

/-- The concrete public encoding of a quotient site at any positive depth. -/
noncomputable def siteAtBits {l : ℕ} (hl : 0 < l) (x : SurfaceHost (Cube D) l)
    (hx : relativeAt l hl x ∈ S) : FieldBit (↥S) (Cube D) l → Bool :=
  Sum.elim (fun u => decide (u=(⟨relativeAt l hl x,hx⟩ : ↥S)))
    (fun z => deckWires l (addressAt l hl (x z.1)) z.2)

/-- Semantics of the raw stable-name processor at one physical depth. -/
def Reconstructs [Fintype Data] (hl : 0 < l) (field : FieldBit (↥S) (Cube D) l → Data)
    (g : Frame (Raw Data V E k w) (Classified Data (↥B.types) V E k w)) : Prop :=
  ∀ {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) l)
    (valid : ∀ i v, relativeAt l hl (sites i v) ∈ S) (charged : ∀ i, (input i).layout.Edge → Bool)
    (site : (parallelPacks input).layout.Site ↪ Fin V) (rows : (parallelPacks input).layout.Edge ↪ Fin E)
    (dummy : Fin E → (parallelPacks input).layout.Site) (x : Raw Data V E k w → Bool),
    PublicEndpoints.Represents (parallelPacks input).layout site rows dummy (x ∘ Sum.inr) →
    (∀ (v : (parallelPacks input).layout.Site) j, x (.inr (.inl (site v,field j))) =
      siteAtBits hl (sites v.1 v.2) (valid _ _) j) →
    (∀ e : (parallelPacks input).layout.Edge, x (.inl (rows e)) = charged e.1 e.2) →
    (∀ i e, charged i e = true → dist (sites i ((input i).layout.src e)) (sites i ((input i).layout.dst e)) ≤ 2*h) →
    ∃ L : Labels B input (positiveMask input sites charged) sites, PhysicalReads B enum hl field input
      (positiveMask input sites charged) sites L rows (g.eval x)

/-- Uniform public reader for raw named cables at any deep input level. -/
theorem reconstruct_frames :
    ∃ cut C e : ℕ, ∀ (l : ℕ) (hl : 0 < l), cut ≤ l → ∀ (Data : Type*) [Fintype Data]
      (V E k w : ℕ) (_ : V ≤ 2^k) (field : FieldBit (↥S) (Cube D) l → Data),
      ∃ g : Frame (Raw Data V E k w) (Classified Data (↥B.types) V E k w),
        g.size ≤ 300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+k+Fintype.card Data+1)^3 +
          (1+E*(C*(l+1)^e+2*Fintype.card B.types+3)) ∧ Reconstructs B enum hl field g := by
  obtain ⟨cut,C,e,rows⟩ := totalTypeRow_frames B
  refine ⟨cut,C,e,?_⟩
  intro l hl hc Data inst V E k w fit field
  cases l with
  | zero => omega
  | succ z =>
    obtain ⟨f,hf,row⟩ := rows z hc
    obtain ⟨g,gs,sem⟩ := physical_batch B enum (E := E) (w := w) field row fit
    refine ⟨g,gs.trans ?_,sem⟩
    gcongr

/-- Per-pack candidate and shift bank. -/
abbrev Motion (M : Type*) (q l copies : ℕ) := Fin copies × (M ⊕ ProductSlots q l)

/-- Real data pins for the histogram, with the selection bank on the left and
the reconstructed public rows on the right. -/
def jointPins (home : Fin E → Fin copies) (field : FieldBit (↥S) (Cube D) (d+2*n+2*n) → Data) :
    JointPins (↥B.types) M (Fin E)
      (Motion M q (d+2*n) copies ⊕ Classified Data (↥B.types) V E k w)
      q (d+2*n) (d+2*n+2*n) w copies where
  home := home
  live i := .inr (.inr (i,.inl ()))
  width i j := .inr (widthPin i j)
  kind i t := .inr (.inr (i,.inr t))
  source i j := .inr (sourcePin enum field i j)
  choice i m := .inl (i,.inl m)
  shift i j := .inl (i,.inr j)

/-- Encoded outputs of the common per-pack choice and translation. -/
def motionWires [DecidableEq M] (pick : Fin copies → M) (shift : Fin copies → Cube D → Deck l) :
    Motion M q l copies → Bool := fun z =>
  z.2.elim (fun m => decide (m=pick z.1)) (productWires l (shift z.1 ∘ enum))

/-- A single recovered set of geometric labels feeds all choices of the
motion bank, without redoing a site lookup or a shortest-lift search. -/
theorem jointReads_of_physical [DecidableEq M] {P : Type} {bits : P → ℕ} {K : Type*}
    (home : Fin E → Fin copies) (field : FieldBit (↥S) (Cube D) (d+2*n+2*n) → Data)
    (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
    (L : Labels B input active sites) (rows : (parallelPacks input).layout.Edge ↪ Fin E)
    (owner : ∀ e, home (rows e) = e.1) (y : Classified Data (↥B.types) V E k w → Bool)
    (hd : 1 ≤ d) (physical : PhysicalReads B enum (by omega) field input active sites L rows y)
    (pick : Fin copies → M) (shift : Fin copies → Cube D → Deck (d+2*n)) :
    JointReads B enum (jointPins B enum home field) input active sites L rows pick shift
      (Sum.elim (motionWires enum pick shift) y) hd :=
  ⟨owner,physical.live,physical.empty,physical.widths,physical.kinds,physical.sources,
    fun _ => rfl,fun _ => rfl⟩

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicSegmentHistogram.lean
section

/-!
# The exact moved histogram from the named geometric network

One public circuit reads the stable source/destination identifiers, recovers
actual shortest oriented types, applies the selected common whole-pack motions,
and returns the integer allocator population at every legal geometric seed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Cover.Frame Cover.AddressCircuit Epoch Catalog Crossing Packing PreparedBins PackMotions
open PublicPopulation Hecke
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D q n copies V E k w : ℕ} {Data M : Type*} [Fintype Data] [Fintype M] [DecidableEq M]
variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
variable (enum : Fin q ≃ Cube D) (perm : M → Equiv.Perm (Cube D))
variable (word : M → ProductSample (lattice 1) elliptic (Cube D) n)

private noncomputable def withMotion {l : ℕ}
    (g : Frame (Raw Data V E k w) (Classified Data (↥B.types) V E k w)) :
    Frame (Motion M q l copies ⊕ Raw Data V E k w)
      (Motion M q l copies ⊕ Classified Data (↥B.types) V E k w) :=
  parallelFrame (Frame.initial Sum.inl) (g.subst (Frame.initial Sum.inr))

omit [DecidableEq M] in
private theorem withMotion_eval {l : ℕ} (g : Frame (Raw Data V E k w) (Classified Data (↥B.types) V E k w))
    (b : Motion M q l copies → Bool) (x : Raw Data V E k w → Bool) :
    (withMotion B g).eval (Sum.elim b x) = Sum.elim b (g.eval x) := by
  have get : (Frame.initial (Sum.inr : Raw Data V E k w → Motion M q l copies ⊕ Raw Data V E k w)).eval
      (Sum.elim b x) = x := funext fun _ => by simp
  funext j
  cases j <;> simp [withMotion,Frame.subst_eval,get]

/-- Physical meaning of the live fields, moved bin addresses and bin counts
emitted by a stage. The joint lifts are chosen before the pack motion bank. -/
def HistogramRows {d : ℕ} (hd : 1 ≤ d)
    (field : FieldBit (↥S) (Cube D) (d+2*n+2*n) → Data) (home : Fin E → Fin copies)
    (f : Frame (Motion M q (d+2*n) copies ⊕ Raw Data V E k w)
      (Classified Data (↥B.types) V E k w ⊕
        ((Fin E × (ProductSlots q (d+2*n) ⊕ B.Bin)) ⊕ (((Cube D → Deck (d+2*n)) × B.Bin) × Fin w)))) : Prop :=
  ∀ {P : Type} {bits : P → ℕ} {K : Type*} (input : Fin copies → Pack D P bits K)
    (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2*n+2*n))
    (valid : ∀ i v, relativeAt _ (by omega) (sites i v) ∈ S)
    (charged : ∀ i, (input i).layout.Edge → Bool)
    (site : (parallelPacks input).layout.Site ↪ Fin V) (rows : (parallelPacks input).layout.Edge ↪ Fin E)
    (dummy : Fin E → (parallelPacks input).layout.Site) (x : Raw Data V E k w → Bool),
    (∀ e, home (rows e) = e.1) →
    PublicEndpoints.Represents (parallelPacks input).layout site rows dummy (x ∘ Sum.inr) →
    (∀ (v : (parallelPacks input).layout.Site) j, x (.inr (.inl (site v,field j))) =
      siteAtBits (by omega) (sites v.1 v.2) (valid _ _) j) →
    (∀ e : (parallelPacks input).layout.Edge, x (.inl (rows e)) = charged e.1 e.2) →
    (∀ i e, charged i e = true → dist (sites i ((input i).layout.src e))
      (sites i ((input i).layout.dst e)) ≤ 2*h) →
    let active := positiveMask input sites charged
    ∃ L : Labels B input active sites, ∀ (pick : Fin copies → M)
      (shift : Fin copies → Cube D → Deck (d+2*n)),
      let bin := jointTags B perm word input active sites L pick shift
      let run := f.eval (Sum.elim (motionWires enum pick shift) x)
      PhysicalReads B enum (by omega) field input active sites L rows (run ∘ Sum.inl) ∧
      (∀ cable : Active input active, ∃ v, bin ⟨cable.1,cable.2.val⟩ = some v ∧
        ∀ j, run (.inr (.inl (rows ⟨cable.1,cable.2.val⟩,j))) = PublicMovedBin.binWires B enum v j) ∧
      ((∀ z, SeedIntervals.count (parallelPacks input).layout bin z < 2^w) → ∀ z,
        ParseBatchSort.value (fun j => run (.inr (.inr (z,j)))) =
          SeedIntervals.count (parallelPacks input).layout bin z)

set_option maxHeartbeats 1200000 in
/-- Exact aggregate of selected bins, starting with the two actual endpoint IDs
and the site table rather than precomputed cable labels or bin populations. -/
theorem rawHistogram_frames :
    ∃ cut A a C c H b : ℕ, ∀ (d : ℕ) (hd : 1 ≤ d), cut ≤ d+2*n+2*n →
      ∀ (Data : Type*) [Fintype Data] (V E k w copies : ℕ) (_ : V ≤ 2^k)
        (field : FieldBit (↥S) (Cube D) (d+2*n+2*n) → Data) (home : Fin E → Fin copies),
      ∃ f : Frame (Motion M q (d+2*n) copies ⊕ Raw Data V E k w)
        (Classified Data (↥B.types) V E k w ⊕
          ((Fin E × (ProductSlots q (d+2*n) ⊕ B.Bin)) ⊕ (((Cube D → Deck (d+2*n)) × B.Bin) × Fin w))),
        (let v := E + Fintype.card (Cube D → Deck (d+2*n))*Fintype.card B.Bin
         let r := Nat.clog 2 (Fintype.card B.Bin)
         f.size ≤ (300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+k+Fintype.card Data+1)^3 +
           (1+E*(A*(d+2*n+2*n+1)^a+2*Fintype.card B.types+3))) +
           ((1+E*(H*(d+1)^b))+(1+E*(C*(d+1)^c)+(E*r*(2*Fintype.card B.Bin+1)+
             2*(v+1)*laneCost (Nat.clog 2 v) (r+keyWidth q (d+2*n)) w)))) ∧
        HistogramRows B enum perm word hd field home f := by
  obtain ⟨cut,A,a,geom⟩ := reconstruct_frames B enum
  -- A single gate polynomial serves every input wire set and every padded row count.
  obtain ⟨C,c,moves⟩ := joint_frames B enum perm word
  obtain ⟨H,b,placed⟩ := jointRows_frames B enum perm word
  refine ⟨cut,A,a,C,c,H,b,?_⟩
  intro d hd hcut Data inst V E k w copies fit field home
  obtain ⟨g,gs,rg⟩ := geom _ (by omega) hcut Data V E k w fit field
  let pins := jointPins (V := V) (k := k) (w := w) B enum home field (M := M)
  obtain ⟨hist,hs,hm⟩ := moves d hd w copies pins
  obtain ⟨emit,em,he⟩ := placed d hd w copies pins
  let out := parallelFrame (Frame.initial Sum.inr) (parallelFrame emit hist)
  refine ⟨out.subst (withMotion B g),?_,?_⟩
  · simp only [out,Frame.subst_size,withMotion,parallelFrame_size,Frame.initial_size,zero_add]
    exact Nat.add_le_add gs (by simpa only [Fintype.card_fin] using Nat.add_le_add em hs)
  · intro P bits K input sites valid charged site rows dummy x owner names data mask short active
    obtain ⟨L,read⟩ := rg input sites valid charged site rows dummy x names data mask short
    refine ⟨L,?_⟩
    intro pick shift bin run
    let y := Sum.elim (motionWires enum pick shift) (g.eval x)
    have reads := jointReads_of_physical B enum home field input active sites L rows owner (g.eval x) hd read pick shift
    have state : run ∘ Sum.inl = g.eval x := by
      funext j
      simp [run,out,Frame.subst_eval,withMotion_eval]
    refine ⟨state.symm ▸ read,?_,?_⟩
    · intro cable
      obtain ⟨v,hv,encoded⟩ := he input active sites L rows pick shift y reads cable
      exact ⟨v,hv,fun j => by
        simpa only [run,Frame.subst_eval,withMotion_eval,out,parallelFrame_eval_inr,parallelFrame_eval_inl,y]
          using encoded j⟩
    · intro fits z
      have histOK := hm input active sites L rows pick shift y reads fits z
      simpa only [run,out,Frame.subst_eval,withMotion_eval,parallelFrame_eval_inr,y] using histOK

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicSegmentBudget.lean
section

/-!
# Sparse work bound for the public endpoint join and geometric reader

Each of the two endpoint requests per cable is paid for once. The normalized
point tag is a fixed catalog field, the quaternion tile words are linear in
the depth, and optional public payloads may add polynomially many address
bits. The gate bound stays linear in the padded site and cable capacities.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Cover.AddressCircuit Epoch Catalog PublicPopulation TeamScales Filter
open scoped Classical

/-- Exact number of wires holding a public catalogued position. -/
theorem card_fieldBit (T I : Type*) [Fintype T] [Fintype I] (l : ℕ) :
    Fintype.card (FieldBit T I l) = Fintype.card T + 90*Fintype.card I*(l+1) := by
  simp [FieldBit,StackFrame.Slots,AddressCircuit.width]
  ring

/-- The endpoint join and tag reader use linear work in the number of stored
rows up to a polynomial in the binary-field widths and congruence depth. -/
theorem readCost_polylog (A a T : ℕ) :
    ∃ C e : ℕ, ∀ V E k l data L : ℕ, 1 ≤ L → l+1 ≤ L →
      Nat.clog 2 (V+2*E)+k+data+1 ≤ L →
      300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+k+data+1)^3 + (1+E*(A*(l+1)^a+2*T+3)) ≤
        (V+E+1)*C*L^e := by
  refine ⟨600+A+2*T+4,max 3 a,?_⟩
  intro V E k l data L hL hdepth hword
  let N := V+E+1
  let p := max 3 a
  have lanes : V+2*E+1 ≤ 2*N := by dsimp [N]; omega
  have eN : E ≤ N := by dsimp [N]; omega
  have oneN : 1 ≤ N := by dsimp [N]; omega
  have one : 1 ≤ L^p := Nat.one_le_pow _ _ hL
  have hsort := Nat.mul_le_mul (Nat.mul_le_mul_left 300 lanes)
    ((Nat.pow_le_pow_left hword 3).trans (Nat.pow_le_pow_right hL (le_max_left 3 a)))
  have hrow := Nat.mul_le_mul eN (Nat.mul_le_mul_left A
    ((Nat.pow_le_pow_left hdepth a).trans (Nat.pow_le_pow_right hL (le_max_right 3 a))))
  have hpad : E*(2*T+3) ≤ N*(2*T+3)*L^p :=
    (Nat.mul_le_mul_right _ eN).trans (Nat.le_mul_of_pos_right _ one)
  have hone : 1 ≤ N*L^p := Nat.mul_pos oneN one
  change _ ≤ N*(600+A+2*T+4)*L^p
  nlinarith only [hsort,hrow,hpad,hone]

/-- The moved-row emission and full allocator histogram fit the same linear
row-volume bound as the public join. The sort term includes one query for
each legal tile and each relative bin. -/
theorem histogramCost_polylog (A a C c H b T bins : ℕ) :
    ∃ F e : ℕ, ∀ V E k d deep data tiles key w L : ℕ, 1 ≤ L → deep+1 ≤ L → d+1 ≤ L →
      Nat.clog 2 (V+2*E)+k+data+1 ≤ L →
      let v := E+tiles*bins
      let r := Nat.clog 2 bins
      Nat.clog 2 v+(r+key)+w+1 ≤ L →
      (300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+k+data+1)^3 + (1+E*(A*(deep+1)^a+2*T+3))) +
        ((1+E*(H*(d+1)^b)) + (1+E*(C*(d+1)^c) +
          (E*r*(2*bins+1)+2*(v+1)*laneCost (Nat.clog 2 v) (r+key) w))) ≤ (V+E+tiles+1)*F*L^e := by
  obtain ⟨F,e,read⟩ := readCost_polylog A a T
  let r := Nat.clog 2 bins
  let p := max (max e 3) (max b c)
  refine ⟨F+2+H+C+r*(2*bins+1)+400*(bins+1),p,?_⟩
  intro V E k d deep data tiles key w L hL hdeep hd hr v _ hw
  let N := V+E+tiles+1
  have en : E ≤ N := by dsimp [N]; omega
  have hbase : V+E+1 ≤ N := by dsimp [N]; omega
  have hn : 1 ≤ N := by dsimp [N]; omega
  have h1 := Nat.one_le_pow p L hL
  have hOne : 1 ≤ N*L^p := Nat.mul_pos hn h1
  have hpow (u : ℕ) (hu : u ≤ p) := Nat.pow_le_pow_right hL hu
  have hread := (read V E k deep data L hL hdeep hr).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_right F hbase) (hpow e (by dsimp [p]; omega)))
  have row (Q u : ℕ) (hu : u ≤ p) : E*(Q*(d+1)^u) ≤ N*Q*L^p := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul en (Nat.mul_le_mul_left Q ((Nat.pow_le_pow_left hd u).trans (hpow u hu)))
  have hH := row H b (by dsimp [p]; omega)
  have hC := row C c (by dsimp [p]; omega)
  have ht : E*r*(2*bins+1) ≤ N*(r*(2*bins+1))*L^p :=
    (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ en : E*r*(2*bins+1) ≤ N*(r*(2*bins+1))).trans
      (Nat.le_mul_of_pos_right _ h1)
  have vv : v+1 ≤ N*(bins+1) := by dsimp [v,N]; nlinarith
  have lc := (laneCost_le (Nat.clog 2 v) (r+key) w).trans
    (Nat.mul_le_mul_left 200 ((Nat.pow_le_pow_left hw 3).trans (hpow 3 (by dsimp [p]; omega))))
  have hs := Nat.mul_le_mul (Nat.mul_le_mul_left 2 vv) lc
  change _ ≤ N*(F+2+H+C+r*(2*bins+1)+400*(bins+1))*L^p
  nlinarith only [hread,hH,hC,ht,hs,hOne]

variable {D q : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
variable (enum : Fin q ≃ Cube D)

/-- A common threshold and work polynomial apply at every one of a finite
family of stages, even when the catalogs are recursively prepared. -/
theorem finite_reconstruction_cost {J : Type*} [Fintype J] (S : J → Finset (HyperbolicHost (Cube D)))
    (B : ∀ j, PreparedBins D (S j) h η) :
    ∃ cut C e : ℕ, ∀ j l (hl : 0 < l), cut ≤ l → ∀ (Data : Type*) [Fintype Data]
      (V E k w L : ℕ), V ≤ 2^k → 1 ≤ L → l+1 ≤ L →
      Nat.clog 2 (V+2*E)+k+Fintype.card Data+1 ≤ L →
      ∀ field : FieldBit (↥(S j)) (Cube D) l → Data,
      ∃ g, g.size ≤ (V+E+1)*C*L^e ∧ Reconstructs (B j) enum hl field (V := V) (E := E) (k := k) (w := w) g := by
  choose cut A a g using fun j => reconstruct_frames (B j) enum
  choose C e cost using fun j => readCost_polylog (A j) (a j) (Fintype.card (B j).types)
  refine ⟨Finset.univ.sup cut,Finset.univ.sup C,Finset.univ.sup e,?_⟩
  intro j l hl hcut Data inst V E k w L fit hL hd hw field
  obtain ⟨f,hf,sem⟩ := g j l hl ((Finset.le_sup (Finset.mem_univ j)).trans hcut) Data V E k w fit field
  exact ⟨f,hf.trans ((cost j V E k l (Fintype.card Data) L hL hd hw).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Finset.le_sup (Finset.mem_univ j)))
      (Nat.pow_le_pow_right hL (Finset.le_sup (Finset.mem_univ j))))),sem⟩

/-- The actual circuit fits the public reconstruction exponent over all teams
and epochs, under the sparse row caps and binary field widths. -/
theorem eventually_reconstruction_work {J : Type*} [Fintype J]
    (S : J → Finset (HyperbolicHost (Cube D))) (B : ∀ j, PreparedBins D (S j) h η)
    {α τ growth : ℝ} {fan : ℕ} (hα : α < 1/1000) (hτ : 0 < τ) (hτ' : τ < α/100)
    (hfan : 1 ≤ fan) (hteams : τ*Real.logb 2 fan ≤ α) (hg : 1 ≤ growth)
    (hsmall : τ*Real.logb 2 growth ≤ α/10) (u : ℕ) :
    ∃ cut : ℕ, ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A → ∀ Z : ℕ,
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
      ∀ j l (hl : 0 < l), cut ≤ l → ∀ (Data : Type*) [Fintype Data] (V E k w : ℕ),
        V ≤ 2^k → (V+E+1 : ℝ) ≤ A*(r*(n : ℝ)^(9/10 : ℝ))*(growth^epochs τ n * width n α) →
        l+1 ≤ Z*logWidth r n^u → Nat.clog 2 (V+2*E)+k+Fintype.card Data+1 ≤ Z*logWidth r n^u →
        ∀ field : FieldBit (↥(S j)) (Cube D) l → Data,
          ∃ g, Reconstructs (B j) enum hl field (V := V) (E := E) (k := k) (w := w) g ∧
            (epochs τ n : ℝ)*teams α τ fan n*g.size < r*(n : ℝ)^(93/100 : ℝ) := by
  obtain ⟨cut,C,e,frames⟩ := finite_reconstruction_cost enum S B
  obtain ⟨ω,hω,resources⟩ := Packing.eventually_sparse_resources hα hτ hτ' hfan hteams hg hsmall (u*e)
  refine ⟨cut,ω,hω,?_⟩
  intro A hA Z
  filter_upwards [resources 1 (by norm_num),resources (A*C*(Z:ℝ)^e) (by positivity)] with n hlocal htotal
  intro r hr hmax j l hl hcut Data inst V E k w fit hcap hd hw field
  let L := Z*logWidth r n^u
  obtain ⟨f,hs,sem⟩ := frames j l hl hcut Data V E k w L fit (by dsimp [L]; omega) hd hw field
  refine ⟨f,sem,?_⟩
  have hrw := (hlocal r hr hmax).2.1
  simp only [one_mul] at hrw
  have hvol : growth^epochs τ n*(width n α : ℝ) ≤ (n : ℝ)^(1/100 : ℝ) :=
    hrw.trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  have hsz : (f.size : ℝ) ≤ (V+E+1 : ℝ)*C*((Z : ℝ)*(logWidth r n : ℝ)^u)^e := by
    exact_mod_cast hs
  calc
    _ ≤ (epochs τ n : ℝ)*teams α τ fan n*((A*(r*(n : ℝ)^(9/10 : ℝ))*(n : ℝ)^(1/100 : ℝ))*C*
        ((Z : ℝ)*(logWidth r n : ℝ)^u)^e) := by
      have cap := hcap.trans (mul_le_mul_of_nonneg_left hvol (by positivity))
      gcongr
      exact hsz.trans (by gcongr)
    _ = (A*C*(Z : ℝ)^e)*(epochs τ n : ℝ)*teams α τ fan n*(r*(n : ℝ)^(9/10 : ℝ))*
        (n : ℝ)^(1/100 : ℝ)*(logWidth r n : ℝ)^(u*e) := by rw [mul_pow,←pow_mul]; ring
    _ < _ := (htotal r hr hmax).2.2

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicSegmentRoundWork.lean
section

/-!
# Work of the finite sequence of public shortening rounds

The joint congruence threshold and gate polynomial are taken before the
level, the number of copies, and the profile-dependent public arrays. The
number of sites, cables, and tiles is the only linear factor. This includes
both the allocator's actual integer histogram and every moved cable address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Cover.Frame Cover.AddressCircuit Epoch Catalog Hecke TeamScales Filter

variable {J : Type*} [Fintype J] {D q : ℕ} {h η : ℝ} (enum : Fin q ≃ Cube D)
variable (S : J → Finset (HyperbolicHost (Cube D))) (B : ∀ j, PreparedBins D (S j) h η)
variable {M : J → Type*} [∀ j, Fintype (M j)] [∀ j, DecidableEq (M j)]
variable (nWord : J → ℕ) (perm : ∀ j, M j → Equiv.Perm (Cube D))
variable (word : ∀ j, M j → ProductSample (lattice 1) elliptic (Cube D) (nWord j))

/-- Joint polynomial gate bound for any finite sequence of prepared catalogs. -/
theorem finite_histogram_frames :
    ∃ cut F p : ℕ, ∀ j (d : ℕ) (hd : 1 ≤ d), let l := d+2*nWord j
      let deep := l+2*nWord j
      let tiles := Fintype.card (Cube D → Deck l)
      let bins := Fintype.card (B j).Bin
      cut ≤ deep → ∀ (Data : Type*) [Fintype Data] (V E k w copies L : ℕ), V ≤ 2^k →
        1 ≤ L → deep+1 ≤ L → Nat.clog 2 (V+2*E)+k+Fintype.card Data+1 ≤ L →
        Nat.clog 2 (E+tiles*bins)+(Nat.clog 2 bins+keyWidth q l)+w+1 ≤ L →
        ∀ (field : FieldBit (↥(S j)) (Cube D) deep → Data) (home : Fin E → Fin copies),
        ∃ f, f.size ≤ (V+E+tiles+1)*F*L^p ∧
          HistogramRows (B j) enum (perm j) (word j) hd field home (V := V) (k := k) (w := w) f := by
  classical
  choose cut A a C c H b run using fun j => rawHistogram_frames (B j) enum (perm j) (word j)
  choose F p cost using fun j => histogramCost_polylog (A j) (a j) (C j) (c j) (H j) (b j)
    (Fintype.card (B j).types) (Fintype.card (B j).Bin)
  refine ⟨Finset.univ.sup cut,Finset.univ.sup F,Finset.univ.sup p,?_⟩
  intro j d hd l deep tiles bins hcut Data inst V E k w copies L fit hL hdeep hr hw field home
  obtain ⟨f,hf,sem⟩ := run j d hd ((Finset.le_sup (Finset.mem_univ j)).trans hcut)
    Data V E k w copies fit field home
  have hdl : d+1 ≤ L := (show d+1 ≤ deep+1 by dsimp [deep,l]; omega).trans hdeep
  have hs := cost j V E k d deep (Fintype.card Data) tiles (keyWidth q l) w L hL hdeep hdl hr hw
  refine ⟨f,hf.trans (hs.trans ?_),sem⟩
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Finset.le_sup (Finset.mem_univ j)))
    (Nat.pow_le_pow_right hL (Finset.le_sup (Finset.mem_univ j)))

/-- The public gate count, including epochs and teams, fits the exponent
of Proposition 7.2 under the physical descriptor, tile and word caps. -/
theorem eventually_histogram_work {α τ growth : ℝ} {fan : ℕ} (hα : α < 1/1000)
    (hτ : 0 < τ) (hτ' : τ < α/100) (hfan : 1 ≤ fan) (hteams : τ*Real.logb 2 fan ≤ α)
    (hg : 1 ≤ growth) (hsmall : τ*Real.logb 2 growth ≤ α/10) (u : ℕ) :
    ∃ cut : ℕ, ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A → ∀ Z : ℕ,
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
      ∀ j (d : ℕ) (hd : 1 ≤ d), let l := d+2*nWord j
        let deep := l+2*nWord j
        let tiles := Fintype.card (Cube D → Deck l)
        let bins := Fintype.card (B j).Bin
        let L := Z*logWidth r n^u
        cut ≤ deep → ∀ (Data : Type*) [Fintype Data] (V E k w copies : ℕ), V ≤ 2^k →
          (V+E+tiles+1 : ℝ) ≤ A*(r*(n : ℝ)^(9/10 : ℝ))*(growth^epochs τ n * TeamScales.width n α) →
          deep+1 ≤ L → Nat.clog 2 (V+2*E)+k+Fintype.card Data+1 ≤ L →
          Nat.clog 2 (E+tiles*bins)+(Nat.clog 2 bins+keyWidth q l)+w+1 ≤ L →
          ∀ (field : FieldBit (↥(S j)) (Cube D) deep → Data) (home : Fin E → Fin copies),
            ∃ f, HistogramRows (B j) enum (perm j) (word j) hd field home (V := V) (k := k) (w := w) f ∧
              (epochs τ n : ℝ)*teams α τ fan n*f.size < r*(n : ℝ)^(93/100 : ℝ) := by
  obtain ⟨cut,F,p,rows⟩ := finite_histogram_frames enum S B nWord perm word
  obtain ⟨ω,hω,resources⟩ := Packing.eventually_sparse_resources hα hτ hτ' hfan hteams hg hsmall (u*p)
  refine ⟨cut,ω,hω,?_⟩
  intro A hA Z
  filter_upwards [resources 1 (by norm_num), resources (A*F*(Z:ℝ)^p) (by positivity)] with n localCap budget
  intro r hr hmax j d hd l deep tiles bins L hcut Data inst V E k w copies fit hcap hdeep hrw hsw field home
  obtain ⟨f,hs,sem⟩ := rows j d hd hcut Data V E k w copies L fit (by omega) hdeep hrw hsw field home
  refine ⟨f,sem,?_⟩
  have hc := (localCap r hr hmax).2.1
  simp only [one_mul] at hc
  have vol : growth^epochs τ n*(TeamScales.width n α : ℝ) ≤ (n : ℝ)^(1/100 : ℝ) :=
    hc.trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  have size : (f.size : ℝ) ≤ (V+E+tiles+1 : ℝ)*F*((Z : ℝ)*(logWidth r n : ℝ)^u)^p := by
    exact_mod_cast hs
  calc
    _ ≤ (epochs τ n : ℝ)*teams α τ fan n*((A*(r*(n : ℝ)^(9/10 : ℝ))*(n : ℝ)^(1/100 : ℝ))*F*
        ((Z : ℝ)*(logWidth r n : ℝ)^u)^p) := by
      have cap := hcap.trans (mul_le_mul_of_nonneg_left vol (by positivity))
      gcongr
      exact size.trans (by gcongr)
    _ = (A*F*(Z : ℝ)^p)*(epochs τ n : ℝ)*teams α τ fan n*(r*(n : ℝ)^(9/10 : ℝ))*
        (n : ℝ)^(1/100 : ℝ)*(logWidth r n : ℝ)^(u*p) := by rw [mul_pow,←pow_mul]; ring
    _ < _ := (budget r hr hmax).2.2

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicPaddedWords.lean
section

/-!
# Public identifier and count widths for stable shortening rectangles

Expanded local records bound the total cable-bit population, including inactive
cables. A single binary word can hold every stable row identifier and every
possible multiplied seed count. The bit length is logarithmic in the processor
parameters throughout the complete public history.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Cover Epoch Crossing TeamScales Filter Finset
open scoped Classical

/-- Summed expanded records pay for every bit of every old cable, including
cables which are presently uncharged. -/
theorem totalWidth_le_records {D : ℕ} {P T : Type*} [Fintype P] [Fintype T]
    {bits : P → ℕ} (N : Network D P bits) (tile : N.Site → T) (prior payload : N.Site → ℕ)
    (cap : ℕ) (hc : ∀ t, localRecords N true prior payload (fun v => tile v=t) ≤ cap) :
    (∑ e, N.width e) ≤ Fintype.card T * cap := by
  have all := localRecords_near N true prior payload tile Finset.univ
  simp only [Finset.mem_univ] at all
  have widths : (∑ e, N.width e) ≤ localRecords N true prior payload (fun _ => True) := by
    simp only [localRecords,testedWidth,recordCost,↓reduceIte]
    have here := Finset.sum_le_sum (s := Finset.univ) fun e _ => Nat.le_add_left (N.width e) 1
    omega
  exact widths.trans (all.le.trans (by simpa using Finset.sum_le_sum (s := Finset.univ) fun t _ => hc t))

/-- Word width sufficient for both stable endpoint/edge pointers and the
entire multiplied seed pool. -/
def wordSize (sites edges multiplier tiles expanded : ℕ) :=
  Nat.clog 2 (1+sites+edges+multiplier*(tiles*expanded))

theorem wordSize_fits (sites edges multiplier tiles expanded : ℕ) :
    sites ≤ 2^wordSize sites edges multiplier tiles expanded ∧
      edges ≤ 2^wordSize sites edges multiplier tiles expanded ∧
      multiplier*(tiles*expanded) < 2^wordSize sites edges multiplier tiles expanded := by
  have h := Nat.le_pow_clog (by decide : 1<2) (1+sites+edges+multiplier*(tiles*expanded))
  unfold wordSize
  omega

/-- The ordinary address logarithm of §7 equals the binary ceiling logarithm. -/
theorem public_logWidth (n r : ℕ) : logWidth r n = Nat.clog 2 (2*n*r) := by
  unfold logWidth
  rw [← Real.natCeil_logb_natCast]
  norm_cast

/-- With at most a fixed polynomial in the physical length and team size
worth of bits and names, the chosen word width is an explicit constant
multiple of the paper's ordinary address logarithm. -/
theorem wordSize_le_logWidth {n r sites edges multiplier tiles expanded : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hptr : sites+edges+1 ≤ 2*n*r)
    (htiles : tiles ≤ n*r) (hbits : expanded ≤ n) (hm : multiplier ≤ n) :
    wordSize sites edges multiplier tiles expanded ≤ 3*logWidth r n := by
  let U := 2*n*r
  have tilesU : tiles ≤ U := htiles.trans (by dsimp [U]; nlinarith)
  have hb : multiplier*(tiles*expanded) ≤ n*(U*n) := Nat.mul_le_mul hm (Nat.mul_le_mul tilesU hbits)
  have sup : 1+sites+edges+multiplier*(tiles*expanded) ≤ U^3 := by
    have un : 2*n ≤ U := by dsimp [U]; exact Nat.le_mul_of_pos_right _ hr
    have square : n*n + 1 ≤ U*U := by nlinarith [Nat.mul_le_mul un un]
    have use := Nat.mul_le_mul_left U square
    change sites+edges+1 ≤ U at hptr
    nlinarith only [hptr,hb,use]
  rw [public_logWidth]
  apply Nat.clog_le_of_le_pow
  change _ ≤ 2^(3*Nat.clog 2 U)
  rw [mul_comm 3 _,pow_mul]
  exact sup.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) U) 3)

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The exact static rectangle cap throughout the history, in the form used
by the sparse compiler. Its multiplier includes the K children of every node. -/
theorem joinedRows_real_bound {fan : ℕ} (hf : 1 ≤ fan) (rounds extra V bins : ℕ)
    (seeds : ℕ → ℕ → ℕ) (hs : ∀ t j, seeds t j ≤ V*bins) (initial : Shape) {t T j : ℕ}
    (ht : t<T) (hj : j<rounds) (A : ℝ) (ha : 0 ≤ A) {n r : ℕ}
    (hinit : (initial.volume V : ℝ) ≤ A*(r*(n : ℝ)^(9/10 : ℝ))) {α : ℝ} (hw : 1 ≤ width n α) :
    let old := epochRows e fan rounds extra seeds initial t
    let rows := (combineRows e fan (seeds t) (old.subdivide extra) j).parallel fan
    (rows.volume V : ℝ) ≤ A*(r*(n : ℝ)^(9/10 : ℝ))*
      ((epochFactor e fan rounds extra bins : ℝ)^T * width n α) := by
  intro old rows
  have h : (rows.volume V : ℝ) ≤ (epochFactor e fan rounds extra bins : ℝ)^T * initial.volume V := by
    exact_mod_cast joinedRows_le e hf rounds extra V bins seeds hs initial ht hj
  apply h.trans
  have hW : 1 ≤ (width n α : ℝ) := by exact_mod_cast hw
  calc
    _ ≤ (epochFactor e fan rounds extra bins : ℝ)^T * (A*(r*(n : ℝ)^(9/10 : ℝ))) := by gcongr
    _ ≤ _ := by
      let vol := A*(r*(n : ℝ)^(9/10 : ℝ))
      let G := (epochFactor e fan rounds extra bins : ℝ)^T
      change G*vol ≤ vol*(G*(width n α : ℝ))
      calc
        G*vol ≤ (G*vol)*(width n α : ℝ) := le_mul_of_one_le_right (by dsimp [G,vol]; positivity) hW
        _ = _ := by ring

/-- For all large lengths and all team sizes, the true static row-name range
is at most the ordinary processor address range. The fixed extra constant
for the initial grid is absorbed before any team size is selected. -/
theorem eventually_row_names {fan : ℕ} (hf : 1 ≤ fan) (rounds extra bins : ℕ)
    {α τ : ℝ} (hα : α < 1/1000) (hτ : 0 ≤ τ)
    (hg : τ * Real.logb 2 (epochFactor e fan rounds extra bins) ≤ α/10) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, ∀ (V : ℕ) (seeds : ℕ → ℕ → ℕ) (initial : Shape),
      (∀ t j, seeds t j ≤ V*bins) →
      (initial.volume V : ℝ) ≤ A*(r*(n : ℝ)^(9/10 : ℝ)) →
      ∀ t < epochs τ n, ∀ j < rounds,
        let old := epochRows e fan rounds extra seeds initial t
        let rows := (combineRows e fan (seeds t) (old.subdivide extra) j).parallel fan
        rows.volume V ≤ r*n := by
  let G := epochFactor e fan rounds extra bins
  have tend := (tendsto_rpow_atTop (show 0 < (1/20:ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,tend.eventually_ge_atTop A] with n hn hA
  intro r V seeds initial hs hi t ht j hj old rows
  have cap : (rows.volume V : ℝ) ≤ (G : ℝ)^epochs τ n * initial.volume V := by
    exact_mod_cast joinedRows_le e hf rounds extra V bins seeds hs initial ht hj
  have hG := epoch_growth_le (by exact_mod_cast epochFactor_pos e hf rounds extra bins : 1 ≤ (G : ℝ)) hn hτ hg
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn'
  have he : (n : ℝ)^(α/10) ≤ (n : ℝ)^(1/20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
  change A ≤ (n : ℝ)^(1/20 : ℝ) at hA
  have hcap := cap.trans (mul_le_mul (hG.trans he) hi (by positivity) (by positivity))
  have final : (rows.volume V : ℝ) ≤ (r : ℝ)*n := by
    apply hcap.trans
    calc
      _ ≤ (n : ℝ)^(1/20 : ℝ)*((n : ℝ)^(1/20 : ℝ)*(r*(n : ℝ)^(9/10 : ℝ))) := by gcongr
      _ = _ := by
        rw [show (n : ℝ)^(1/20 : ℝ)*((n : ℝ)^(1/20 : ℝ)*(r*(n : ℝ)^(9/10 : ℝ))) =
          r*((n : ℝ)^(1/20 : ℝ)*(n : ℝ)^(1/20 : ℝ)*(n : ℝ)^(9/10 : ℝ)) by ring,
          ←Real.rpow_add hn0,←Real.rpow_add hn0]
        norm_num
  exact_mod_cast final

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicPreBatch.lean
section

/-!
# Assembling the actual pack-site inputs from selected motions and raw site rows

The one-hot choice is rewired by the fixed permutation of candidate numbers.
All old site and common translation wires are copied from the same raw geometry
and motion bank used by the histogram. Only the complete seed table needs
literal gates. Unoccupied old site names may contain arbitrary bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Epoch Catalog Cover Cover.AddressCircuit PublicSegments Crossing
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped Classical

variable {D q : ℕ} {S : Finset (HyperbolicHost (Cube D))} {M Data : Type*} {A : Type}
variable [Fintype M] [Fintype Data]

/-- The actual producer input: one selected candidate and shift per pack,
plus the raw stable site and cable fields of the preceding geometry. -/
abbrev PreInput (M Data : Type*) (q l copies sites edges k w : ℕ) :=
  Motion M q l copies ⊕ Raw Data sites edges k w

/-- Fixed seed metadata for every reserved geometric address, including seeds
whose cable population is zero. -/
noncomputable def seedBits (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D) {l seeds : ℕ}
    (seed : A ≃ Fin seeds) (code : A → Fin pat.bins) (tile : A → Cube D → Deck l)
    (i : Fin seeds) : Fin pat.bins ⊕ ProductSlots q l → Bool :=
  Sum.elim (fun b => decide (b=code (seed.symm i))) (productWires l (tile (seed.symm i) ∘ enum))

/-- Wire interpretation of every prepared row column. No data-dependent
gather occurs at the old site rows. -/
noncomputable def preFields (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D) {d copies sites edges k w seeds : ℕ}
    (motion : M ≃ Fin pat.moves) (field : FieldBit (↥S) (Cube D) (d+2*pat.depth+2*pat.depth) → Data)
    (seed : A ≃ Fin seeds) (code : A → Fin pat.bins) (tile : A → Cube D → Deck (d+2*pat.depth))
    (x : PreInput M Data q (d+2*pat.depth) copies sites edges k w → Bool) :
    BatchPorts q pat S d copies sites seeds → Bool
  | .inl (i,.inl u) => x (.inl (i,.inl (motion.symm u)))
  | .inl (i,.inr j) => x (.inl (i,.inr j))
  | .inr (.inl (r,.inl t)) => x (.inr (.inr (.inl (r,field (.inl t)))))
  | .inr (.inl (r,.inr (i,j))) => x (.inr (.inr (.inl (r,field (.inr (enum i,j))))))
  | .inr (.inr (i,j)) => seedBits enum pat seed code tile i j

/-- Literal seed rows cost one gate per actual seed bit. Every copy bank and
every old site payload is forwarded by a wire. The same circuit accepts all
geometric branches at the chosen dimensions. -/
theorem preBatchPorts_frames (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D)
    (d copies sites edges k w : ℕ) (motion : M ≃ Fin pat.moves)
    (field : FieldBit (↥S) (Cube D) (d+2*pat.depth+2*pat.depth) → Data) {seeds : ℕ}
    (seed : A ≃ Fin seeds) (code : A → Fin pat.bins) (tile : A → Cube D → Deck (d+2*pat.depth)) :
    ∃ f : Frame (PreInput M Data q (d+2*pat.depth) copies sites edges k w) (BatchPorts q pat S d copies sites seeds),
      f.size ≤ seeds*(pat.bins+90*q*(d+2*pat.depth+1)) ∧
      ∀ x, f.eval x = preFields enum pat motion field seed code tile x := by
  let X := PreInput M Data q (d+2*pat.depth) copies sites edges k w
  let Y := Fin seeds × (Fin pat.bins ⊕ ProductSlots q (d+2*pat.depth))
  let lits (j : Y) : Expr X := .const (seedBits enum pat seed code tile j.1 j.2)
  let bank := (Frame.initial (id : X → X)).step lits
  let pin : BatchPorts q pat S d copies sites seeds → X ⊕ Y
    | .inl (i,.inl u) => .inl (.inl (i,.inl (motion.symm u)))
    | .inl (i,.inr j) => .inl (.inl (i,.inr j))
    | .inr (.inl (r,.inl t)) => .inl (.inr (.inr (.inl (r,field (.inl t)))))
    | .inr (.inl (r,.inr (i,j))) => .inl (.inr (.inr (.inl (r,field (.inr (enum i,j))))))
    | .inr (.inr j) => .inr j
  refine ⟨bank.withInput.select pin,?_,?_⟩
  · simp only [Frame.select_size,Frame.withInput_size]
    apply (Frame.step_size_le (Frame.initial id) lits 1 (fun _ => le_rfl)).trans_eq
    simp [Y,ProductSlots,StackFrame.Slots,Cover.AddressCircuit.width]; ring_nf; simp
  · intro x
    funext j
    rcases j with ⟨i,u|u⟩ | ⟨r,t|⟨i,j⟩⟩ | ⟨s,j⟩ <;>
      simp only [Frame.select_eval,pin,Frame.withInput_eval_inl,Frame.withInput_eval_inr,bank,
        Frame.step_eval,lits,Expr.eval,preFields]

/-- Reading a genuine lifted site in the raw table supplies exactly the
normalized tag and modular carry used by the geometric row circuit. -/
theorem siteAtBits_lift {S : Finset (HyperbolicHost (Cube D))} {z : ℕ} (hz : 0 < z)
    (u : HyperbolicHost (Cube D)) (x : SurfaceHost (Cube D) z) (proj : productProjection z u = x)
    (hx : relativeAt z hz x ∈ S) (hu : normalize u ∈ S) :
    siteAtBits hz x hx = Sum.elim (fun t => decide (t=(⟨normalize u,hu⟩ : ↥S)))
      (fun j => deckWires z (carry u j.1 : Deck z) j.2) := by
  subst x
  cases z with
  | zero => omega
  | succ z => rfl

variable {P : Type*} {bits : P → ℕ} {K : Type*} [Field K] {m : ℕ} [NeZero D] [Fintype A]

omit [Fintype M] [Fintype Data] [Field K] [Fintype A] in
/-- At each occupied site the copied input wires are exactly its actual
selected motion, posttranslation, catalog tag and tile. At each seed the
literal bank names the geometric chart and its tile. -/
theorem preFields_reads [DecidableEq M] (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D)
    (N : Pack D P bits K) (bin : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    {d lev copies sites edges seeds k w : ℕ} (home : Fin sites → Fin copies)
    (g : CombiningStep.Placement (m := m) N bin perm (Cube D) (SurfaceHost (Cube D) (lev+1)))
    (a : PublicPlacement pat S N bin perm lev g) (old : N.layout.Site ↪ Fin sites) (seed : A ≃ Fin seeds)
    (motion : M ≃ Fin pat.moves) (field : FieldBit (↥S) (Cube D) (d+2*pat.depth+2*pat.depth) → Data)
    (pick : Fin copies → M) (shift : Fin copies → Cube D → Deck (d+2*pat.depth))
    (code : A → Fin pat.bins) (tile : A → Cube D → Deck (d+2*pat.depth))
    (raw : Raw Data sites edges k w → Bool) (hz : 0 < d+2*pat.depth+2*pat.depth)
    (pos : N.layout.Site → SurfaceHost (Cube D) (d+2*pat.depth+2*pat.depth))
    (valid : ∀ v, relativeAt _ hz (pos v) ∈ S) (proj : ∀ v, productProjection _ (a.oldLift v) = pos v)
    (payload : ∀ v j, raw (.inr (.inl (old v,field j))) = siteAtBits hz (pos v) (valid v) j)
    (chosen : ∀ v, motion (pick (home (old v))) = a.copyMotion v)
    (post : ∀ v i, shift (home (old v)) i = (a.oldDeck v i : Deck (d+2*pat.depth)))
    (hc : ∀ s, code s = a.code s) (ht : ∀ s i, tile s i = (a.deck s i : Deck (d+2*pat.depth))) :
    PlacementReads N bin perm enum pat S home g a old seed.toEmbedding
      (preFields enum pat motion field seed code tile (Sum.elim (motionWires enum pick shift) raw)) := by
  constructor
  · intro v
    have hp (t) := congrFun (siteAtBits_lift hz (a.oldLift v) (pos v) (proj v) (valid v) (a.oldType v)) t
    funext j
    rcases j with j | t | ⟨i,j⟩ | ⟨i,j⟩
    · change decide (motion.symm j = pick (home (old v))) = decide (j = a.copyMotion v)
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,← chosen v,motion.symm_apply_eq]
    · exact (payload v (.inl t)).trans (hp (.inl t))
    · change deckWires _ (shift (home (old v)) (enum i)) j = _
      rw [post]
      rfl
    · exact (payload v (.inr (enum i,j))).trans (hp (.inr (enum i,j)))
  · intro s j
    rcases j with b | ⟨i,j⟩
    · change decide (b=code (seed.symm (seed s))) = decide (b=a.code s)
      rw [seed.symm_apply_apply,hc]
    · change deckWires _ (tile (seed.symm (seed s)) (enum i)) j = _
      rw [seed.symm_apply_apply,ht]
      rfl

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedHistoryRectangles.lean
section

/-! # Charging nested Boolean epochs at their real sparse site and cable rectangles -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Crossing Shortening.PublicCapacity Shortening.Adaptive Packing TeamScales Filter VPVNP.VerifierNetwork

variable {D m k b : ℕ} {K : Type*} [Field K] (paid : PaidIdentity K D m)

/-- The measured per-row work of a public node on its actual site/cable rectangle. -/
def rowWork (C V L exp : ℕ) (s : Shape) : ℕ := C * s.volume V * L^exp

/-- The actual gate and count-field bounds on the bottom, both boundaries of every
epoch, and every combined child tuple. They use the specified seed numbers at
each level and include the raw joined children in the inner node's rectangle. -/
structure RectangleWork {T : ℕ} {σ : Type} [Fintype σ] {O : ℕ → Type} {W G : ℕ → ℕ → Type}
    [∀ t, Fintype (O t)] [∀ t j, Fintype (W t j)] [∀ t j, Fintype (G t j)]
    (extra V L C exp : ℕ) (seeds : ℕ → ℕ → ℕ) (init : Shape) (f : Frame σ (O 0))
    (inner : ∀ t, t<T → Steps k b (W t) (G t))
    (pre : ∀ t, t<T → Frame (Fin (k^b) × O t) (Fin (k^b) × W t 0))
    (post : ∀ t, t<T → Frame ((Fin (k^b) × O t) ⊕ W t b) (O (t+1))) : Prop where
  /-- Fixed bottom bundle geometry. -/
  leaf : f.size+1 ≤ rowWork C V L exp init
  /-- Input subdivision reads this epoch's original site pack. -/
  start : ∀ t ht, (pre t ht).size ≤ rowWork C V L exp (epochRows paid k b extra seeds init t)
  /-- The seam motion uses the final sewn directory at this epoch. -/
  finish : ∀ t ht, (post t ht).size ≤ rowWork C V L exp (epochRows paid k b extra seeds init (t+1))
  /-- The actual gate count and literal count-field size of every internal round. -/
  round : ∀ t (ht : t<T) j (hj : j<b),
    let old := epochRows paid k b extra seeds init t
    let sub := (combineRows paid k (seeds t) (old.subdivide extra) j).parallel k
    (inner t ht j hj).size + (2*k+4) ≤ rowWork C V L exp sub ∧ Fintype.card (G t j) ≤ rowWork C V L exp sub

set_option maxHeartbeats 900000 in
/-- The entire realized rectangular epoch traversal, including its actual guess bank,
fits below exponent 0.92. The only size assumptions refer to individual public frames
and fields on the actual rectangles. The factor for reserved seeds and bands follows
from the concrete allocation recurrence. -/
theorem eventually_rectangular_history_92 {α τ : ℝ} (extra bins C exp Q : ℕ)
    (hα : α < 1/1000) (hτ : 0<τ) (hτ' : τ<α/100) (hk : 0<k)
    (hteams : τ*Real.logb 2 (k^b : ℕ) ≤ α)
    (growth : τ*Real.logb 2 (Shortening.PublicCapacity.epochFactor paid k b extra bins) ≤ α/10) :
    ∃ ω : ℝ, 0<ω ∧ ∀ A : ℝ, 0≤A → ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r → (r:ℝ) ≤ 2^((n:ℝ)^ω) →
      let T := epochs τ n
      ∀ (V : ℕ) (seeds : ℕ → ℕ → ℕ) (init : Shape),
        (∀ t j, seeds t j ≤ V*bins) → (init.volume V:ℝ) ≤ A*(r*(n:ℝ)^(9/10:ℝ)) →
      ∀ (σ : Type) [Fintype σ] (O : ℕ → Type) (W G : ℕ → ℕ → Type)
        [∀ t, Fintype (O t)] [∀ t j, Fintype (W t j)] [∀ t j, Fintype (G t j)]
        (f : Frame σ (O 0)) (inner : ∀ t, t<T → Steps k b (W t) (G t))
        (pre : ∀ t, t<T → Frame (Fin (k^b) × O t) (Fin (k^b) × W t 0))
        (post : ∀ t, t<T → Frame ((Fin (k^b) × O t) ⊕ W t b) (O (t+1))),
        RectangleWork paid extra V (logWidth r n) C exp seeds init f inner pre post →
        ((Q*(compile (nestedSteps inner pre post) T le_rfl (repeatLeaf (k^b) f T)).size +
          Fintype.card (Slot (k^b) (fun t => Slot k (G t) b) T) : ℕ) : ℝ) < r*(n:ℝ)^(92/100:ℝ) := by
  let g := Shortening.PublicCapacity.epochFactor paid k b extra bins
  have hg : 1≤g := epochFactor_pos paid hk b extra bins
  obtain ⟨ω,hω,work⟩ := eventually_nested_history_92 b exp Q hα hτ hτ' hk hteams
    (by exact_mod_cast hg : 1≤(g:ℝ)) growth
  refine ⟨ω,hω,fun A hA => ?_⟩
  filter_upwards [work (C*A) (by positivity), eventually_ge_atTop 1] with n hwork hn
  intro r hr hr' T V seeds init hseeds hinit σ _ O W G _ _ _ f inner pre post measured
  let L := logWidth r n
  let vol := g^T * init.volume V
  let M := C*vol*L^exp
  have hboundary (t : ℕ) (ht : t≤T) : (epochRows paid k b extra seeds init t).volume V ≤ vol :=
    (epochRows_le paid hk b extra V bins seeds hseeds init t).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hg ht))
  have hrow {s : Shape} (cap : s.volume V ≤ vol) : rowWork C V L exp s ≤ M :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ cap)
  have hw : (1:ℝ) ≤ width n α := by
    have hα0 : 0≤α := by linarith
    have hnat : 1 ≤ width n α := Nat.le_floor (by simpa using Real.one_le_rpow (by exact_mod_cast hn : 1≤(n:ℝ)) hα0)
    exact_mod_cast hnat
  have cap : (M:ℝ) ≤ C*A*(r*(n:ℝ)^(9/10:ℝ))*((g:ℝ)^T*width n α)*(logWidth r n:ℝ)^exp := by
    dsimp [M,vol,L]
    push_cast
    calc
      _ ≤ (C:ℝ)*((g:ℝ)^T*(A*(r*(n:ℝ)^(9/10:ℝ))))*(logWidth r n:ℝ)^exp := by gcongr
      _ ≤ (C:ℝ)*((g:ℝ)^T*(A*(r*(n:ℝ)^(9/10:ℝ))))*(width n α:ℝ)*(logWidth r n:ℝ)^exp := by
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hw) (by positivity)
      _ = _ := by ring
  apply hwork r hr hr' M cap σ O W G f inner pre post
  · exact measured.leaf.trans (hrow (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega : 0<g))))
  · intro t ht
    exact ⟨(measured.start t ht).trans (hrow (hboundary t ht.le)),
      (measured.finish t ht).trans (hrow (hboundary (t+1) ht))⟩
  · intro t ht j hj
    exact (measured.round t ht j hj).1.trans (hrow (joinedRows_le paid hk b extra V bins seeds hseeds init ht hj))
  · intro t ht j hj
    exact (measured.round t ht j hj).2.trans (hrow (joinedRows_le paid hk b extra V bins seeds hseeds init ht hj))

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicPreBatchSample.lean
section

/-!
# Site reconstruction for the same selected geometric sample as the histogram

Use the actual permutation and Hecke words to index the finite pattern. The
forward deck translation multiplies all sites in that copy, and the seed
array enumerates the genuine product tile and relative chart bin. The site
table only reads occupied old slots.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Cover Cover.Frame Cover.AddressCircuit Hecke Epoch Catalog Framed Crossing CombiningStep Packing PackMotions
open PreparedBins PublicSegments
open scoped Classical

variable {D n m q copies d lev : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
variable (B : PreparedBins D S h η) (enum : Fin q ≃ Cube D)
variable {M : Type} [DecidableEq M] (index : M ≃ PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)

/-- Relative site pattern used by this prepared segment catalog. -/
noncomputable abbrev sitePattern := publicPattern (fun t : B.types => t.val.radius) B.chart n

/-- The finite selector's candidate index in the site's canonical motion ordering. -/
noncomputable def candidateIndex : M ≃ Fin (sitePattern (n := n) B).moves :=
  index.trans (publicMoveCode (fun t : B.types => t.val.radius) B.chart n)

/-- Reading the selected candidate from the whole-pack sample uses the selector's own ordering. -/
noncomputable def sampledChoice {l : ℕ} (s : PackSample (lattice 1) elliptic (Cube D) l n) : M :=
  index.symm (s.1,s.2.1)

/-- Reindexing a quotient name changes only the expression for its integer depth. -/
def deckCast {a b : ℕ} (h : a=b) (x : Deck a) : Deck b := h ▸ x

private theorem deckCast_out {a b : ℕ} (h : a=b) (x : Deck a) :
    deckCast h x = (x.out : Deck b) := by
  cases h
  exact (QuotientGroup.out_eq' x).symm

private theorem projection_cast {I : Type} {a b : ℕ} (h : a=b) (x : HyperbolicHost I) :
    productProjection b x = levelCast h (productProjection a x) := by cases h; rfl

variable [NeZero D] {P : Type} {bits : P → ℕ} {K : Type*}
variable (input : Fin copies → Pack D P bits K)
variable (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (lev+1+2*n))
variable (active : ∀ i, (input i).layout.Edge → Bool) (L : Labels B input active sites)
variable (ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (lev+1) n)

set_option maxHeartbeats 1200000 in
/-- Site rows and histogram rows use the same labels and the same whole-pack
sample. Starting with only the actual raw site fields and selected motions,
the compiled preparation satisfies every occupied site and seed read of the
physical combining step. -/
theorem sampled_preFields_reads {V E k w seeds : ℕ} {Data : Type*} (hd : 1 ≤ d)
    (level : lev+1=d+2*n) (home : Fin V → Fin copies) (old : (parallelPacks input).layout.Site ↪ Fin V)
    (owner : ∀ v, home (old v) = v.1)
    (seed : ((Cube D → Deck (lev+1)) × B.Bin) ≃ Fin seeds)
    (field : FieldBit (↥S) (Cube D) (d+2*n+2*n) → Data) (raw : Raw Data V E k w → Bool)
    (lifts : ∀ i, (input i).layout.Site → HyperbolicHost (Cube D))
    (hlifts : ∀ i v, productProjection (lev+1+2*n) (lifts i v) = sites i v)
    (hmem : ∀ i v, normalize (lifts i v) ∈ S)
    (valid : ∀ (v : (parallelPacks input).layout.Site), relativeAt (d+2*n+2*n) (by omega)
      (levelCast (congrArg (·+2*n) level) (sites v.1 v.2)) ∈ S)
    (payload : ∀ (v : (parallelPacks input).layout.Site) j, raw (.inr (.inl (old v,field j))) =
      siteAtBits (by omega) (levelCast (congrArg (·+2*n) level) (sites v.1 v.2)) (valid v) j)
    (g : Placement (m := m) (parallelPacks input) (jointBin input (B.tag input active L.kind L.lift) ω)
      (CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart) (Cube D) (SurfaceHost (Cube D) (lev+1)))
    (hold : g.old = movedOld input ω sites)
    (hchart : g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart)
    (hproject : g.project = fun a => tileProject a.1) :
    let radius := fun t : B.types => t.val.radius
    let bin := jointBin input (B.tag input active L.kind L.lift) ω
    let perm := CanonicalPlacement.perm radius B.chart
    let pub := publicPlacementForBin radius B.chart input sites ω bin S lifts hlifts hmem g hold hchart hproject
    let choices := fun i => sampledChoice index (ω i)
    let shifts := fun i j => deckCast level ((ω i).2.2 j)
    let x := Sum.elim (motionWires enum choices shifts) raw
    PlacementReads (parallelPacks input) bin perm enum (sitePattern B) S home g pub old seed.toEmbedding
      (preFields enum (sitePattern B) (candidateIndex B index) field seed (seedCode radius B.chart n)
        (fun a i => deckCast level (a.1 i)) x) := by
  intro radius bin perm pub choices shifts x
  have lift (v : (parallelPacks input).layout.Site) : productProjection (d+2*n+2*n) (lifts v.1 v.2) =
      levelCast (congrArg (·+2*n) level) (sites v.1 v.2) := by
    rw [← hlifts v.1 v.2]
    exact projection_cast _ _
  apply preFields_reads enum (sitePattern B) (parallelPacks input) bin perm home g pub old seed
    (candidateIndex B index) field choices shifts _ _ raw (by change 0 < d+2*n+2*n; omega)
    (fun v => levelCast (congrArg (·+2*n) level) (sites v.1 v.2)) valid lift payload
  · intro v
    rw [owner]
    exact congrArg (publicMoveCode radius B.chart n) (index.apply_symm_apply ((ω v.1).1,(ω v.1).2.1))
  · intro v i
    rw [owner]
    exact deckCast_out level ((ω v.1).2.2 i)
  · intro s; rfl
  · intro s i
    exact deckCast_out level (s.1 i)

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicTraceMotion.lean
section

/-!
# Recovering the shared forward motions from the concentration circuit

Each score trace reports one candidate and its pullback tile. The physical
site and histogram stages share the same inverse, computed once per pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Cover Cover.Frame Cover.AddressCircuit Epoch PublicSegments Hecke PreparedBins
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

/-- Compile the forward translation bank for all packs, using exactly the
one-hot motion and pullback key emitted by the concentration trace. -/
theorem traceMotion_frames :
    ∃ C e : ℕ, ∀ {D q : ℕ} (enum : Fin q ≃ Cube D) (B : Type) [Fintype B]
      (l m w copies : ℕ),
      ∃ f : Frame (PackTracePins B q l m w copies) (Motion (Fin m) q l copies),
        f.size ≤ 1+copies*(1+q*C*(l+1)^e) ∧
        ∀ (x : PackTracePins B q l m w copies → Bool) (pick : Fin copies → Fin m)
          (pull : Fin copies → Fin q → Deck l),
          (∀ i j, x (.inr (i,.inl j)) = true ↔ j = pick i) →
          (∀ i j, x (.inr (i,.inr j)) = keyWord q l (pull i) j) →
          f.eval x = motionWires enum pick (fun i => (pull i ∘ enum.symm)⁻¹) := by
  obtain ⟨C,e,make⟩ := inverseKey_frames
  refine ⟨C,e,?_⟩
  intro D q enum B inst l m w copies
  let Src := PackTracePins B q l m w copies
  obtain ⟨inv,hs,he⟩ := make q l
  let pins (i : Fin copies) : Frame Src (Fin (keyWidth q l)) :=
    Frame.initial (fun j => .inr (i,.inr j))
  let each (i : Fin copies) := inv.subst (pins i)
  obtain ⟨all,hall,out⟩ := Crossing.exists_parallelFrames
    (out := fun _ : Fin copies => ProductSlots q l) each
  let route : Motion (Fin m) q l copies → Src ⊕ (Σ _ : Fin copies, ProductSlots q l)
    | (i,.inl j) => .inl (.inr (i,.inl j))
    | (i,.inr j) => .inr ⟨i,j⟩
  refine ⟨all.withInput.select route,?_,?_⟩
  · have hsum : all.size ≤ 1+copies*inv.size := by simpa [each,pins] using hall
    exact hsum.trans (Nat.add_le_add_left (Nat.mul_le_mul_left copies hs) 1)
  · intro x pick pull flag key
    have hkey (i : Fin copies) : (pins i).eval x = keyWord q l (pull i) := by
      funext j; simpa only [pins,Frame.initial_eval] using key i j
    funext z
    rcases z with ⟨i,j|⟨c,j⟩⟩
    · simp only [Frame.select_eval,route,Frame.withInput_eval_inl,motionWires,Sum.elim_inl]
      exact Bool.eq_iff_iff.mpr ((flag i j).trans decide_eq_true_iff.symm)
    · simp only [Frame.select_eval,route,Frame.withInput_eval_inr,out,each,Frame.subst_eval,hkey,he,
        motionWires,Sum.elim_inr,productWires,Pi.inv_apply,Function.comp_apply,Equiv.symm_apply_apply]

set_option maxHeartbeats 900000 in
/-- The selector indices and forward translations obtained from a physical
concentration witness coincide with the candidate and shifts consumed by
the canonical site pattern. -/
theorem deckSample_motionWires {D q l l' n m copies : ℕ} (enum : Fin q ≃ Cube D)
    (index : Fin m ≃ PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n)
    (level : l=l') (pick : Fin copies → Fin m) (pull : Fin copies → Fin q → Deck l) :
    let ω := fun i => deckSample enum index (pick i,pull i)
    motionWires enum (fun i => sampledChoice index (ω i))
      (fun i j => deckCast level ((ω i).2.2 j)) =
      motionWires enum pick (fun i j => deckCast level ((pull i ∘ enum.symm)⁻¹ j)) := by
  cases level
  dsimp only
  have h (i : Fin copies) : sampledChoice index (deckSample enum index (pick i,pull i)) = pick i :=
    index.symm_apply_apply (pick i)
  simp_rw [h]
  rfl

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicSelectorWord.lean
section

/-!
# One public word for geometric counts and the conditional-choice scores

The charge comparisons square populations and multiply by the product-cover
volume. A fixed multiple of the common processor address width accommodates
these scores as well as the stable site and edge pointers. Its sorting pad
only enters the physical circuit size through its logarithm.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open TeamScales Cover.AddressCircuit

/-- The expanded per-tile record bound supplies the selector's maximum
candidate-cell count, including all currently uncharged physical cables. -/
theorem selector_count_bound {D : ℕ} {P Tile : Type*} [Fintype P] [Fintype Tile] {bits : P → ℕ}
    (N : Crossing.Network D P bits) (tile : N.Site → Tile) (prior payload : N.Site → ℕ) (cap n r : ℕ)
    (hc : ∀ t, localRecords N true prior payload (fun v => tile v=t) ≤ cap)
    (hv : Fintype.card Tile ≤ 2*n*r) (hl : cap ≤ 2*n*r) :
    (∑ e, N.width e) ≤ (2*n*r)^2 :=
  (totalWidth_le_records N tile prior payload cap hc).trans (by simpa [sq] using Nat.mul_le_mul hv hl)

/-- Numerical range of the actual candidate comparator, including its sorting
pad and the stable-row names passed through its public front end. -/
theorem selector_word_ranges (n r vol P fan H rows sites : ℕ)
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hvol : vol ≤ 2*n*r) (hp : P ≤ 2*n*r)
    (hk : fan ≤ 2*n*r) (hc : H ≤ (2*n*r)^2) (he : rows ≤ 2*n*r) (hv : sites ≤ 2*n*r) :
    let W := 60*logWidth r n
    let T := 2^W
    P < T ∧ H < T ∧ packRunWidth vol P fan H ≤ W ∧ rows ≤ T ∧ sites ≤ T ∧
      W ≤ Nat.clog 2 (T+1) ∧ Nat.clog 2 (T+vol+2)+1 ≤ W+3 := by
  intro W T
  let U := 2*n*r
  let L := logWidth r n
  have hU : 2 ≤ U := by dsimp [U]; nlinarith [Nat.mul_le_mul hn hr]
  have hu1 : 1 ≤ U := by omega
  have usq : U ≤ U^2 := by simpa [sq] using Nat.le_mul_of_pos_right U (by omega : 0 < U)
  have sCap : vol+P+fan+H+2 ≤ U^5 := by
    have five : 5 ≤ U^3 := (by decide : 5 ≤ (2:ℕ)^3).trans (Nat.pow_le_pow_left hU _)
    calc
      _ ≤ 5*U^2 := by change H ≤ U^2 at hc; omega
      _ ≤ U^3*U^2 := Nat.mul_le_mul_right _ five
      _ = _ := (pow_add U 3 2).symm
  have base : U ≤ 2^L := by
    rw [show L = Nat.clog 2 U from public_logWidth n r]
    exact Nat.le_pow_clog (by decide) _
  have logarithm : Nat.clog 2 (vol+P+fan+H+2) ≤ 5*L := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.mul_comm,pow_mul]
    exact sCap.trans (Nat.pow_le_pow_left base _)
  have pack : packWidth vol P fan H ≤ W :=
    (packWidth_le _ _ _ _).trans (by change 12*_ ≤ 60*L; omega)
  obtain ⟨pf,hf,run⟩ := packWidth_fits vol P fan H
  have lift : 2^packWidth vol P fan H ≤ T := Nat.pow_le_pow_right (by decide) pack
  have ulim : U ≤ T := base.trans (Nat.pow_le_pow_right (by decide) (by change L ≤ 60*L; omega))
  have pad : W ≤ Nat.clog 2 (T+1) :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr (Nat.lt_succ_self T) |>.le
  have depth : Nat.clog 2 (T+vol+2) ≤ W+2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    change T+vol+2 ≤ T*4
    omega
  exact ⟨pf.trans_le lift,hf.trans_le lift,run.trans pack,he.trans ulim,hv.trans ulim,pad,by omega⟩

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedGridWidthBudget.lean
section

/-! # Total width of the public neighbor grid

The paper routes one fixed width along every directed channel. Multiplying
the two rounded endpoint capacities by the number of sites recovers the
total leaf and vertex budgets, up to one additional site count each. The
cubic diameter of the deck contributes three binary address logarithms.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open CoverScale TeamScales
open scoped Classical

private theorem block_product_le (n V : ℕ) :
    V * blockWidth n V ≤ n + V := by
  unfold blockWidth
  rw [Nat.ceilDiv_eq_add_pred_div]
  exact (Nat.mul_div_le _ _).trans (by omega)

/-- The depth of a stable product deck with at most the physical slot
budget is bounded by the actual machine address width. -/
theorem depth_le_logWidth (I : Type) [Fintype I] [Nonempty I] {d r n : ℕ}
    (hv : sites I (d+1) ≤ r*n) : d ≤ logWidth r n := by
  have hpow : 2^d ≤ sites I (d+1) := by
    rw [sites_stable]
    have hv1 : 0 < sites I 1 := Fintype.card_pos
    exact (Nat.pow_le_pow_left (one_lt_factor I) _).trans (Nat.le_mul_of_pos_right _ hv1)
  rw [Shortening.PublicCapacity.public_logWidth]
  exact (Nat.le_log_of_pow_le (by decide) hpow).trans ((Nat.log_le_clog 2 _).trans
    (Nat.clog_mono_right _ (hv.trans (by nlinarith))))

/-- Every site and uniform Cayley channel, with the rounded block widths and
the actual integral congestion bound used by the public routing. The bound
is independent of the private routing choices and of the team size. -/
theorem grid_width_budget_with_factor (I : Type) [Fintype I] [Nonempty I] {q d r n s : ℕ} {τ C : ℝ} (hC : 1 ≤ C)
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hτ : 0 ≤ τ)
    (hsite : (sites I (d+1) : ℝ) ≤ r * (n : ℝ) ^ (9/10 : ℝ)) (hs : (s : ℝ) ≤ C * volume τ r n) :
    let V := sites I (d+1)
    let H := cableWidth (I → Cover.Deck (d+2)) (endpointBudget (r*n) s V) (q*(1+3*d^3))
    (V : ℝ) * H ≤ (96 * (4*q+1) + 1 : ℝ) * (C * volume τ r n) * (logWidth r n : ℝ)^3 := by
  let V := sites I (d+1)
  let L := logWidth r n
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hL : 1 ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from Shortening.PublicCapacity.public_logWidth ..]
    have h := Nat.clog_mono_right 2 (show 2 ≤ 2*n*r by nlinarith)
    exact (show 1 = Nat.clog 2 2 by decide).le.trans h
  have hV : V ≤ r*n := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul]
    apply hsite.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    simpa using (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (9/10:ℝ) ≤ 1))
  have hslots : ((r*n : ℕ) : ℝ) ≤ volume τ r n := by
    rw [Nat.cast_mul]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    simpa using (Real.rpow_le_rpow_of_exponent_le hn' (by linarith : 1 ≤ 1+τ/20))
  have hbudget : volume τ r n ≤ C * volume τ r n :=
    le_mul_of_one_le_left ((Nat.cast_nonneg (r*n)).trans hslots) hC
  have hd : d ≤ L := depth_le_logWidth I hV
  have hc : Nat.clog 2 V ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from Shortening.PublicCapacity.public_logWidth ..]
    exact Nat.clog_mono_right 2 (hV.trans (by nlinarith))
  have hh : q*(1+3*d^3)+1 ≤ (4*q+1)*L^3 := by
    have hp := Nat.pow_le_pow_left hd 3
    have hp' : 1 ≤ L^3 := Nat.one_le_pow _ _ hL
    nlinarith [Nat.mul_le_mul_left q hp,Nat.mul_le_mul_left q hp']
  have endp : V * endpointBudget (r*n) s V ≤ 3*(r*n+s+2*V) := by
    unfold endpointBudget
    have h1 := block_product_le (r*n) V
    have h2 := block_product_le s V
    nlinarith
  have hlog : L ≤ L^3 := by nlinarith [Nat.one_le_pow 2 L hL,Nat.mul_le_mul_left L (Nat.one_le_pow 2 L hL)]
  have hcount : Fintype.card (I → Cover.Deck (d+2)) = V := by
    unfold V sites
    simp only [← Nat.card_eq_fintype_card]
  let H := cableWidth (I → Cover.Deck (d+2)) (endpointBudget (r*n) s V) (q*(1+3*d^3))
  have hraw : V*H ≤ (24*(r*n+s+2*V)*(4*q+1)+V)*L^3 := by
    unfold H cableWidth
    rw [hcount]
    calc
      _ = 8*(V*endpointBudget (r*n) s V)*(q*(1+3*d^3)+1) + V*Nat.clog 2 V := by ring
      _ ≤ 8*(3*(r*n+s+2*V))*((4*q+1)*L^3) + V*L^3 := by
        gcongr; exact hc.trans hlog
      _ = _ := by ring
  have hv' : (V : ℝ) ≤ volume τ r n := (Nat.cast_le.mpr hV).trans hslots
  have hraw' : (V : ℝ)*H ≤ (24*((r*n : ℕ)+s+2*(V : ℝ))*(4*q+1)+V)*(L : ℝ)^3 := by
    exact_mod_cast hraw
  let B := C * volume τ r n
  have hvB : (V : ℝ) ≤ B := hv'.trans hbudget
  apply hraw'.trans
  calc
    _ ≤ (24*(B+B+2*B)*(4*q+1)+B)*(L : ℝ)^3 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply add_le_add _ hvB
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add (add_le_add (hslots.trans hbudget) hs) (mul_le_mul_of_nonneg_left hvB (by norm_num))
    _ = _ := by dsimp only [B]; ring

/-- The unit-volume specialization of the uniform grid bound. -/
theorem grid_width_budget (I : Type) [Fintype I] [Nonempty I] {q d r n s : ℕ} {τ : ℝ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hτ : 0 ≤ τ)
    (hsite : (sites I (d+1) : ℝ) ≤ r * (n : ℝ) ^ (9/10 : ℝ)) (hs : (s : ℝ) ≤ volume τ r n) :
    let V := sites I (d+1)
    let H := cableWidth (I → Cover.Deck (d+2)) (endpointBudget (r*n) s V) (q*(1+3*d^3))
    (V : ℝ) * H ≤ (96 * (4*q+1) + 1 : ℝ) * volume τ r n * (logWidth r n : ℝ)^3 := by
  simpa only [one_mul] using
    (grid_width_budget_with_factor I (q := q) (s := s) (C := 1) le_rfl hn hr hτ hsite (by simpa only [one_mul] using hs))

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI

end
