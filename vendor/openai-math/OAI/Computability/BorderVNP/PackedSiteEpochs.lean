-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.DiagonalTaggedHistoryStorage
import OAI.Computability.BorderVNP.CrossingCellBoxStaging
import OAI.Computability.BorderVNP.ShortenPreparedMean
import OAI.Computability.BorderVNP.ShortenEpochRoundClosure
import OAI.Computability.BorderVNP.PackedHistogram
import OAI.Computability.BorderVNP.PackedGridRepeat
import OAI.Computability.BorderVNP.CoverHeckeCorrespondence
import OAI.Computability.BorderVNP.PackedInitialLayout

-- OAI/Computability/BorderVNP/ShortenEpochQuotientRecords.lean
section

/-! # Uniform tile caps for the quotient-sewn physical layout -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.CombiningStep

open Crossing Cover Epoch Finset SeedIntervals
open scoped Classical

variable {D m d : ℕ} [NeZero D] {I B : Type} [Fintype I] [Fintype B]
    {K : Type*} [Field K] {P : Type*} {bits : P → ℕ}

variable (p : Pack D P bits K) (bin : p.layout.Edge → Option ((I → Deck (d+1)) × B))
    (perm : Fin D → Equiv.Perm ((I → Deck (d+1)) × B)) (e : PaidIdentity K D m) (positive : p.layout.Edge → Bool)
    (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1))) (q : Counts e p bin perm)

/-- Each old-side hook end and its new-side attachment lie within a uniform
distance. This estimate applies also to hooks of zero width. -/
theorem Placement.hook_attachment_distance {h ν : ℝ} (hν : 0 ≤ ν)
    (fits : g.fits p bin perm positive h ν) :
    let t := partition p.layout bin perm m
    let G := seedNetwork e _ (p := pieces (m := m) p bin perm) t (bundle p.layout bin perm m positive) q
    ∀ k, dist (g.old (oldHookSite (layout p.layout bin perm m) t.selected k))
      (g.postSites p bin perm e positive q (.inr ((t.parallel G).attach k))) ≤ 2*h + ν/4*h := by
  intro t G k
  obtain ⟨⟨a,u⟩,rfl⟩ := t.portIndex.surjective k
  let C := g.chart a
  let π := g.project a
  let v := (G a).attach u
  let x := (G a).position v
  let z := (bundle p.layout bin perm m positive a).terminal u
  have ho : g.old (oldHookSite (layout p.layout bin perm m) t.selected (t.includePort a u)) =
      π (g.lift a u) := by
    refine Eq.trans ?_ (g.projects a u).symm
    cases u <;> rfl
  have hn : g.postSites p bin perm e positive q (.inr ((t.parallel G).attach (t.includePort a u))) =
      π (C.atSite x) :=
    congrArg (fun s => g.postSites p bin perm e positive q (.inr s)) (t.attach_include G a u)
  rw [show t.portIndex ⟨a,u⟩ = t.includePort a u from rfl,ho,hn]
  apply (g.nonexpanding a _ _).trans
  have ht := dist_triangle (g.lift a u) (C.atTerminal z) C.center
  rw [Epoch.SeedChart.dist_atTerminal_center C (fits.1 a).1] at ht
  have hx := Epoch.SeedChart.dist_atSite_center C (fits.1 a).1 x ((G a).in_ball v)
  have hd := dist_triangle (g.lift a u) C.center (C.atSite x)
  rw [dist_comm C.center (C.atSite x)] at hd
  have hz := mul_le_mul_of_nonneg_left (fits.1 a).2 (show 0 ≤ ν/4 by positivity)
  linarith only [hd,ht,hx,fits.2 a u,(fits.1 a).2,hz]

private theorem nearby_tiles {ρ : ℝ} :
    ∃ V : ℕ, ∀ d, ∃ near : (I → Deck (d+1)) → Finset ((I → Deck (d+1))),
      (∀ t, (near t).card ≤ V) ∧ ∀ x y : SurfaceHost I (d+1), dist x y ≤ ρ →
      productTileName d x ∈ near (productTileName d y) := by
  obtain ⟨V,hV⟩ := quotient_seed_neighbors (I := I) (B := Unit) ρ
  refine ⟨V,?_⟩
  intro d
  obtain ⟨near,hin,_,hm⟩ := hV d
  refine ⟨fun t => (near t).image Prod.fst,fun t => card_image_le.trans (by simpa using hin t),?_⟩
  exact fun x y hd => mem_image_of_mem _ (hm x y hd ())

/-- One constant controls the physical descriptor and expanded-record counts
after the simultaneous replacements at every depth. Only the chart fit, the
actual input-midpoint addresses, and the donor seed center's tile are supplied.
All incidence and finite-neighborhood bounds are discharged geometrically. -/
theorem physical_quotient_record_cap (hm : 0 < m) (h ν : ℝ) (hh : 0 ≤ h) (hν : 0 ≤ ν) :
    ∃ C : ℕ, ∀ d, ∀ {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
        (bin : p.layout.Edge → Option ((I → Deck (d+1)) × B)) (perm : Fin D → Equiv.Perm ((I → Deck (d+1)) × B))
        (positive : p.layout.Edge → Bool) (g : Placement (m := m) p bin perm I (SurfaceHost I (d+1))),
      g.fits p bin perm positive h ν →
      ∀ (oldMid : p.layout.Edge → SurfaceHost I (d+1)),
      (∀ c a, bin c = some a → a.1 = productTileName d (oldMid c) ∧
        dist (oldMid c) (g.old (p.layout.src c)) ≤ dist (g.old (p.layout.src c)) (g.old (p.layout.dst c))/2) →
      (∀ a, (perm 0 a).1 = productTileName d (g.project a (g.chart a).center)) →
      ∀ (q : Counts e p bin perm) (expanded : Bool) (prior payload : p.layout.Site → ℕ) (M : ℕ),
      (∀ o, localRecords p.layout expanded prior payload (fun v => productTileName d (g.old v) = o) ≤ M) →
      let t := partition p.layout bin perm m
      let b := bundle p.layout bin perm m positive
      let j := blocks p.layout bin perm m
      ∀ o, 1 + localRecords (physical p bin perm e positive q) expanded
        (sewnPrior e j (p := pieces (m := m) p bin perm) t b q prior)
        (sewnPayload e j (p := pieces (m := m) p bin perm) t b q payload)
        (fun v => productTileName d (g.postSites p bin perm e positive q v) = o) ≤ C * (1+M) := by
  classical
  let ρ := 2*h + ν/4*h
  have hr : h ≤ ρ := by dsimp [ρ]; nlinarith only [hh,mul_nonneg hν hh]
  obtain ⟨V,hV⟩ := nearby_tiles (I := I) (ρ := ρ)
  obtain ⟨L,hL⟩ := quotient_seed_neighbors (I := I) (B := B) ρ
  let S := L * Fintype.card B
  let U := 1 + V + S*V
  refine ⟨1+(3*Fintype.card (Band D)+profilePayloadBound e)*U+S*profileDescriptorBound e,?_⟩
  intro d P _ bits p bin perm positive g fits oldMid hmid hctr q expanded prior payload M hcap t b j o
  obtain ⟨neighbor,hcard,hmem⟩ := hV d
  obtain ⟨seeds,hseeds,_,hseedmem⟩ := hL d
  let near := (seeds o).map (perm 0).symm.toEmbedding
  let tiles := insert o (neighbor o ∪ (seeds o).biUnion (fun a => neighbor a.1))
  have hnear (a : (I → Deck (d+1)) × B) : a ∈ near ↔ perm 0 a ∈ seeds o := by simp [near]
  have htiles : tiles.card ≤ U := by
    have hbi := card_biUnion_le (s := seeds o) (t := fun a => neighbor a.1)
    have hs : (∑ a ∈ seeds o, (neighbor a.1).card) ≤ S*V :=
      (sum_le_sum (s := seeds o) fun a _ => hcard a.1).trans (by simpa using Nat.mul_le_mul_right V (hseeds o))
    have hi := card_insert_le o (neighbor o ∪ (seeds o).biUnion (fun a => neighbor a.1))
    have hu := card_union_le (neighbor o) ((seeds o).biUnion (fun a => neighbor a.1))
    have hn := hcard o
    dsimp only [tiles,U]
    omega
  have hncard : near.card ≤ S := (card_map _).le.trans (hseeds o)
  let tile := fun v => productTileName d (g.old v)
  let post := fun v => productTileName d (g.postSites p bin perm e positive q v) = o
  apply physical_records_le p bin perm e hm positive q expanded prior payload tile tiles near post
    M U S hcap htiles hncard
  · intro v hv
    exact (show tile v = o from hv) ▸ mem_insert_self _ _
  · intro k hk
    have he := hmem _ _ (g.hook_attachment_distance p bin perm e positive q hν fits k)
    change productTileName d _ = o at hk
    rw [hk] at he
    exact mem_insert_of_mem (mem_union_left _ he)
  · intro a v hv
    let G := seedNetwork e j (p := pieces (m := m) p bin perm) t b q
    let x := g.project a ((g.chart a).atSite ((G a).position v))
    have hd : dist x (g.project a (g.chart a).center) ≤ ρ :=
      (g.nonexpanding a _ _).trans ((Epoch.SeedChart.dist_atSite_center _ (fits.1 a).1 _ ((G a).in_ball v)).trans
        ((fits.1 a).2.trans hr))
    have he := hseedmem _ x ((dist_comm _ _).le.trans hd) (perm 0 a).2
    rw [←hctr,show productTileName d x = o from hv] at he
    exact (hnear a).mpr he
  · intro c a ha hc
    obtain ⟨ht,hd⟩ := hmid c (perm 0 a) hc
    have hlen := g.bin_length c (perm 0 a) hc
    have hb : dist (g.old (p.layout.src c)) (oldMid c) ≤ ρ := by
      rw [dist_comm]; linarith only [hd,hlen,(fits.1 (perm 0 a)).2,hr]
    have he := hmem _ _ hb
    rw [←ht] at he
    exact mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr ⟨_,(hnear a).mp ha,he⟩))

end Shortening.CombiningStep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenRetainedLoadStep.lean
section

/-!
# Retained records of a chosen shortening step

The prior records and private payload are attached to the actual sites of the
histogram-selected output. The sewing bound uses all records of the moved input,
including both ends of uncharged cables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PlacedStep

open Crossing Cover Epoch SeedIntervals CombiningStep Packing
open scoped Classical

variable {D m d d' k : ℕ} [NeZero D] {K : Type*} [Field K] {I B P : Type}
    [Fintype I] [Fintype B] [Fintype P] {bits : P → ℕ}
    {child : Fin k → PlacedPack D P bits K I d} (s : PlacedStep m B d' child)
    (e : PaidIdentity K D m) (q : s.Index e)

/-- Prior records on retained input sites of this particular output histogram. -/
noncomputable def resultPrior (prior : ∀ i, (child i).pack.layout.Site → ℕ) :
    (s.result e q).pack.layout.Site → ℕ :=
  let p := parallelPacks fun i => (child i).pack
  sewnPrior e (blocks p.layout s.bin s.perm m) (p := pieces (m := m) p s.bin s.perm)
    (partition p.layout s.bin s.perm m) (bundle p.layout s.bin s.perm m s.positive) q
    (fun v => prior v.1 v.2)

/-- Retained private data and the new term-table uses in this output histogram. -/
noncomputable def resultPayload (payload : ∀ i, (child i).pack.layout.Site → ℕ) :
    (s.result e q).pack.layout.Site → ℕ :=
  let p := parallelPacks fun i => (child i).pack
  sewnPayload e (blocks p.layout s.bin s.perm m) (p := pieces (m := m) p s.bin s.perm)
    (partition p.layout s.bin s.perm m) (bundle p.layout s.bin s.perm m s.positive) q
    (fun v => payload v.1 v.2)

/-- Output cost in the actual tile containing each site, in descriptor or expanded mode. -/
noncomputable def resultLocalRecords (expanded : Bool)
    (prior payload : ∀ i, (child i).pack.layout.Site → ℕ) (o : I → Deck (d'+1)) : ℕ :=
  localRecords (s.result e q).pack.layout expanded (s.resultPrior e q prior) (s.resultPayload e q payload)
    (fun v => productTileName d' ((s.result e q).site v) = o)

/-- A fixed sewing constant controls the records of every chosen profile once the
tile cap on the moved disjoint union is known. The midpoint and center conditions
are exactly those satisfied by the prepared-bin placements. -/
theorem placed_result_localRecords (hm : 0 < m) (h ν : ℝ) (hh : 0 ≤ h) (hν : 0 ≤ ν) :
    ∃ C : ℕ, ∀ {d d' k : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
      (child : Fin k → PlacedPack D P bits K I d) (s : PlacedStep m B d' child),
      s.placed.fits _ s.bin s.perm s.positive h ν →
      ∀ oldMid : (parallelPacks fun i => (child i).pack).layout.Edge → SurfaceHost I (d'+1),
      (∀ c a, s.bin c = some a → a.1 = productTileName d' (oldMid c) ∧
        dist (oldMid c) (s.placed.old ((parallelPacks fun i => (child i).pack).layout.src c)) ≤
          dist (s.placed.old ((parallelPacks fun i => (child i).pack).layout.src c))
            (s.placed.old ((parallelPacks fun i => (child i).pack).layout.dst c)) / 2) →
      (∀ a, (s.perm 0 a).1 = productTileName d' (s.placed.project a (s.placed.chart a).center)) →
      ∀ (q : s.Index e) (expanded : Bool) (prior payload : ∀ i, (child i).pack.layout.Site → ℕ) (M : ℕ),
      (∀ o, localRecords (parallelPacks fun i => (child i).pack).layout expanded
        (fun v => prior v.1 v.2) (fun v => payload v.1 v.2) (fun v => productTileName d' (s.placed.old v) = o) ≤ M) →
      ∀ o, 1 + s.resultLocalRecords e q expanded prior payload o ≤ C * (1+M) := by
  obtain ⟨C,cap⟩ := physical_quotient_record_cap (I := I) (B := B) e hm h ν hh hν
  refine ⟨C,?_⟩
  intro d d' k P _ bits child s fits mid hmid hctr q ex prior payload M hmoved o
  exact cap d' _ s.bin s.perm s.positive s.placed fits mid hmid hctr q ex _ _ M hmoved o

end Shortening.PlacedStep

namespace Shortening.PreparedBins

open Crossing Epoch Cover Cover.Frame Hecke Framed PackMotions CombiningStep Packing
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K]
    {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
    (e : PaidIdentity K D m)

/-- Prepared labels and the chosen whole-pack samples discharge the midpoint and
center hypotheses for the record cap of every actual output histogram. -/
theorem placed_result_localRecords (hm : 0 < m) {ν : ℝ} (hh : 0 ≤ h) (hν : 0 ≤ ν) :
    ∃ C : ℕ, ∀ {d n k : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
      (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n)),
      let input := fun i => (child i).pack
      let active := fun i => (child i).active
      let sites := childSites child
      ∀ (L : Labels B input active sites) (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)
        (g : Placement (m := m) (parallelPacks input) (jointBin input (B.tag input active L.kind L.lift) ω)
          (CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart) (Cube D) (SurfaceHost (Cube D) (d+1))),
      g.old = movedOld input ω sites →
      g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart →
      g.project = (fun a => tileProject a.1) →
      g.fits _ _ _ (fun _ => true) h ν →
      let step := B.placedStep child L ω g
      ∀ (q : step.Index e) (expanded : Bool) (prior payload : ∀ i, (child i).pack.layout.Site → ℕ) (M : ℕ),
      (∀ o, localRecords (parallelPacks input).layout expanded (fun v => prior v.1 v.2)
        (fun v => payload v.1 v.2) (fun v => productTileName d (movedOld input ω sites v) = o) ≤ M) →
      ∀ o, 1 + step.resultLocalRecords e q expanded prior payload o ≤ C * (1+M) := by
  obtain ⟨C,cap⟩ := PlacedStep.placed_result_localRecords (I := Cube D) (B := B.Bin) e hm h ν hh hν
  refine ⟨C,?_⟩
  intro d n k P _ bits child input active sites L ω g hold hchart hproject fits step q ex prior payload M hload o
  obtain ⟨mid,addr,hmid,hctr⟩ := B.physical_midpoints input active sites L ω g hold hchart hproject
  apply cap child step fits mid (fun c a hc => (hmid c a hc).2) hctr q ex prior payload M _ o
  intro t
  change localRecords (parallelPacks input).layout ex _ _ (fun v => productTileName d (g.old v) = t) ≤ M
  rw [hold]
  exact hload t

/-- The records of the actual chosen profile are bounded directly in terms of
the largest input tile load. The constant is fixed before the cover depth, the
fan-in, the input packs and all the sampled motions and histograms. -/
theorem result_localRecords_of_children (n : ℕ) (hm : 0 < m) {ν : ℝ} (hh : 0 ≤ h) (hν : 0 ≤ ν) :
    ∃ C : ℕ, ∀ d {k : ℕ} [NeZero k] {P : Type} [Fintype P] {bits : P → ℕ}
      (child : Fin k → PlacedPack D P bits K (Cube D) ((d+1)+2*n)),
      let input := fun i => (child i).pack
      let active := fun i => (child i).active
      let sites := childSites child
      ∀ (L : Labels B input active sites) (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+2) n)
        (g : Placement (m := m) (parallelPacks input) (jointBin input (B.tag input active L.kind L.lift) ω)
          (CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart) (Cube D) (SurfaceHost (Cube D) (d+2))),
      g.old = movedOld input ω sites →
      g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart →
      g.project = (fun a => tileProject a.1) →
      g.fits _ _ _ (fun _ => true) h ν →
      let step := B.placedStep child L ω g
      ∀ (q : step.Index e) (expanded : Bool) (prior payload : ∀ i, (child i).pack.layout.Site → ℕ) (M : ℕ),
      (∀ i t, localRecords (child i).pack.layout expanded (prior i) (payload i)
        (fun v => productTileName ((d+1)+2*n) ((child i).site v) = t) ≤ M) →
      ∀ o, 1 + step.resultLocalRecords e q expanded prior payload o ≤ C * k * (1+M) := by
  obtain ⟨C,cap⟩ := B.placed_result_localRecords e hm hh hν
  obtain ⟨N,move⟩ := moved_children_localRecords D n
  refine ⟨C*(1+N),?_⟩
  intro d k _ P _ bits child input active sites L ω g hold hchart hproject fits step q ex prior payload M hin o
  have moved := move d child ω prior payload ex M hin
  have bound := cap child L ω g hold hchart hproject fits q ex prior payload (N*k*M) moved o
  have hk : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hbase : 1 ≤ (1+N)*k := by simpa using Nat.mul_le_mul (show 1 ≤ 1+N by omega) hk
  have hinc : N*k ≤ (1+N)*k := Nat.mul_le_mul_right k (by omega)
  calc
    _ ≤ C * (1+N*k*M) := bound
    _ ≤ C * ((1+N)*k + (1+N)*k*M) :=
      Nat.mul_le_mul_left C (Nat.add_le_add hbase (Nat.mul_le_mul_right M hinc))
    _ = _ := by ring

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenStageRecords.lean
section

/-!
# Keeping both physical record bounds on the selected stage path

The record bound quantifies over all prior records and private payloads
on the actual child sites and over both counting modes. One joint choice
of motion and placement supplies the analytic measurements, successor
catalog membership and physical record update for every histogram.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Cover Epoch Crossing Adaptive
open scoped Classical

variable {D m k b d d' : ℕ} [NeZero D] {K : Type*} [Field K] {I P B : Type} [Fintype I]
    [Fintype B] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}

/-- A uniform bound on descriptor count and expanded weight at every
output tile, for arbitrary input site data on this exact chosen step. -/
def PlacedStep.RecordFactor (s : PlacedStep m B d' child) (e : PaidIdentity K D m) (C : ℕ) : Prop :=
  ∀ [Fintype P] (q : s.Index e) (ex : Bool) (prior payload : ∀ i, (child i).pack.layout.Site → ℕ) (M : ℕ),
    (∀ i t, localRecords (child i).pack.layout ex (prior i) (payload i)
      (fun v => productTileName d ((child i).site v) = t) ≤ M) →
    ∀ o, 1 + s.resultLocalRecords e q ex prior payload o ≤ C*k*(1+M)

namespace Adaptive

variable {e : PaidIdentity K D m} {hCap hSaving ν : ℝ} {S : Finset (HyperbolicHost I)}

/-- A stage's jointly realizable record factor. All future table entries,
fan-ins, quotient levels, and histograms use the same C. -/
def StageTemplate.HasRecordFactor (t : StageTemplate e I hCap hSaving ν S) (C : ℕ) : Prop :=
  ∀ (d : ℕ), t.floor ≤ d → ∀ {k : ℕ} (hk : 0 < k) {P : Type} {bits : P → ℕ}
    (child : Fin k → PlacedPack D P bits K I (d+2*t.word)), (∀ i, Catalog.PlacedAt S hCap (child i)) →
    ∃ s : PlacedStep m t.Bin d child,
      Nonempty (PlacedStep.Measurements s hk hSaving ν t.meanFactor t.motionFactor) ∧
        s.RecordFactor e C ∧ ∀ q : s.Index e, Catalog.PlacedAt t.nextSites hCap (s.result e q)

/-- Transport the joint record and motion certificate along a scheduled level equality. -/
theorem StageTemplate.HasRecordFactor.atLevel {t : StageTemplate e I hCap hSaving ν S} {C : ℕ}
    (cert : t.HasRecordFactor C) {old next : ℕ} (heq : old = next+2*t.word) (hf : t.floor ≤ next)
    (hk : 0 < k) (child : Fin k → PlacedPack D P bits K I old) (valid : ∀ i, Catalog.PlacedAt S hCap (child i)) :
    ∃ s : PlacedStep m t.Bin next child,
      Nonempty (PlacedStep.Measurements s hk hSaving ν t.meanFactor t.motionFactor) ∧
        s.RecordFactor e C ∧ ∀ q : s.Index e, Catalog.PlacedAt t.nextSites hCap (s.result e q) := by
  subst old
  exact cert next hf hk child valid

/-- One actual program carries both its measurements and a uniform record
factor for each selected step. All stored sites, wires and payload slots
are the physical output of that same selected histogram. -/
theorem StagePath.program_at_start_records (path : StagePath b e I hCap hSaving ν)
    (C : Fin b → ℕ) (hc : ∀ i, (path.pattern i).HasRecordFactor (C i))
    (last lastFloor high : ℕ) (hh : path.threshold last lastFloor ≤ high) (hk : 0 < k) :
    ∃ F : Program (B := fun i => (path.pattern i).Bin) e (fun j (p : path.State P bits k last high j) => p.val),
      (∀ i c, Nonempty (PlacedStep.Measurements (F.step i c) hk hSaving ν
        (path.pattern i).meanFactor (path.pattern i).motionFactor)) ∧
      (∀ i c, (F.step i c).RecordFactor e (C i)) ∧
      ∀ i c q, (F.advance i c q).val = (F.step i c).result e q := by
  let word := fun i => (path.pattern i).word
  let terminal := high - Levels.totalDrop word last
  obtain ⟨_,_,floor⟩ := Levels.of_start word last lastFloor (fun i => (path.pattern i).floor) hh
  apply path.exists_program_with last high hk (fun i _ s => s.RecordFactor e (C i))
  intro i c
  obtain ⟨s,meas,records,closed⟩ := (hc i).atLevel (Levels.step_depth word terminal last i)
    (floor i) hk (fun j => (c j).val) (fun j => (c j).property)
  exact ⟨s,meas,records,fun q => path.next i ▸ closed q⟩

end Adaptive
end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenActualRecordTemplate.lean
section

/-!
# Actual measured stage preparations retaining the record certificate

The selected physical child labels, Hecke samples, canonical charts and
histogram network are shared by the length, concentration and record proofs.
Thus the same finite templates suffice for every tile depth, every positive
fan-in and every choice of input tables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch Cover Cover.Frame Framed Adaptive CombiningStep
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

set_option maxHeartbeats 900000 in
/-- A prepared bin system supplies a jointly measured stage and a uniform
physical record factor. The source labels and motion of a child tuple are
chosen once for all histogram branches and all site payloads. -/
theorem PreparedBins.stageTemplate_records {S : Finset (HyperbolicHost (Cube D))} {h H ν θ η : ℝ}
    (B : PreparedBins D S h η) (hm : 0 < m) (hh : 0 ≤ h) (hH : h ≤ H) (ht : 0 ≤ θ)
    (hθ : θ ≤ ν) (hsafe : θ ≤ 4) (hη : η ≤ θ/4) :
    ∃ t : StageTemplate e (Cube D) h H ν S, ∃ C : ℕ, t.HasRecordFactor C := by
  obtain ⟨n,l,u,v,hu,hv,run⟩ := (B.eventually_measured (K := K) hh hη).exists
  obtain ⟨C,records⟩ := B.result_localRecords_of_children e n hm hh ht
  have joint (d : ℕ) (hd : max 1 l ≤ d) {k : ℕ} (hk : 0 < k) {P : Type} {bits : P → ℕ}
      (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))
      (prep : ∀ i, Catalog.PlacedAt S h (child i)) :
      ∃ s : PlacedStep m B.Bin d child, Nonempty (PlacedStep.Measurements s hk H ν u v) ∧
        s.RecordFactor e C ∧ ∀ q : s.Index e, Catalog.PlacedAt (B.successorSites n e) h (s.result e q) := by
    cases d with
    | zero => omega
    | succ d =>
      let : NeZero k := ⟨Nat.ne_of_gt hk⟩
      obtain ⟨L,ω,g,hold,hchart,hproject,⟨measure⟩⟩ := run (d+1) ((le_max_right ..).trans hd) (m := m) hk child
        (fun i => (prep i).sites) (fun i => (prep i).short) (fun i => (prep i).midpoint)
      let s := B.placedStep child L ω g
      have wide : Nonempty (PlacedStep.Measurements s hk H ν u v) :=
        ⟨{measure with fits := s.placed.fits_mono _ s.bin s.perm s.positive hH hθ measure.fits}⟩
      refine ⟨s,wide,?_,?_⟩
      · intro fp
        exact records d child L ω g hold hchart hproject measure.fits
      · intro q
        obtain ⟨sites,cap⟩ := B.result_catalog child L ω g e (fun i => (prep i).sites)
          hold hchart hproject hsafe measure.fits q
        exact Catalog.PlacedAt.result e s q _ _ sites cap
  let t : StageTemplate e (Cube D) h H ν S := {
    Bin := B.Bin
    nextSites := B.successorSites n e
    word := n
    floor := max 1 l
    meanFactor := u
    motionFactor := v
    nonneg := ⟨hu,hv⟩
    run := fun d hd {_} hk {_ _} child prep => (joint d hd hk child prep).imp fun _ hs => ⟨hs.1,hs.2.2⟩ }
  exact ⟨t,C,joint⟩

/-- The common short scale works for every subsequent finite catalog, with
both measured rows and all physical records certified on one selected operation. -/
theorem exists_record_templates {H ν : ℝ} (hm : 0 < m) (hH : 0 < H) (hν : 0 < ν) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1/8 ∧ ∀ S : Finset (HyperbolicHost (Cube D)),
      ∃ t : StageTemplate e (Cube D) h H ν S, ∃ C : ℕ, t.HasRecordFactor C := by
  let θ := min ν 1
  have ht : 0 < θ := lt_min hν zero_lt_one
  let η := θ/4
  obtain ⟨h₀,hp,charts⟩ := exists_preparedBins (D := D) (show 0 < η from div_pos ht (by norm_num))
  let h := min (min H h₀) (1/8)
  have hh : 0 < h := lt_min (lt_min hH hp) (by norm_num)
  have small : h ≤ min H h₀ := min_le_left ..
  refine ⟨h,hh,min_le_right ..,?_⟩
  intro S
  obtain ⟨B⟩ := charts h ⟨hh,small.trans (min_le_right ..)⟩ S
  exact B.stageTemplate_records e hm hh.le (small.trans (min_le_left ..)) ht.le (min_le_left ..)
    ((min_le_right ν 1).trans (by norm_num)) le_rfl

/-- The entire relative site sequence and all its record constants are
chosen from the original catalog and finite number of rounds before
the fan-in, depth and physical leaf tuple. -/
theorem exists_record_path {H ν : ℝ} (hm : 0 < m) (hH : 0 < H) (hν : 0 < ν) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1/8 ∧ ∀ (b : ℕ) (initial : Finset (HyperbolicHost (Cube D))),
      ∃ path : StagePath b e (Cube D) h H ν, path.catalog 0 = initial ∧
      ∃ C : Fin b → ℕ, ∀ i, (path.pattern i).HasRecordFactor (C i) := by
  obtain ⟨h,hh,hshort,prep⟩ := exists_record_templates e hm hH hν
  refine ⟨h,hh,hshort,?_⟩
  intro b initial
  obtain ⟨path,hpath,hcert⟩ := exists_stage_path_with (e := e) b initial
    (fun _ t => ∃ C : ℕ, t.HasRecordFactor C) prep
  choose C hC using hcert
  exact ⟨path,hpath,C,hC⟩

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenSiteExecution.lean
section

/-!
# The execution underlying the physical site epoch

Keep the actual adaptive program, its measured steps and local record
bounds, the tensor-preserving input subdivisions, and the rounded terminal
histograms together. A single program at a given depth and external port
list acts on every possible tuple of input networks and site placements.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Cover Epoch Epoch.Round Adaptive Packing Catalog Filter
open scoped Classical Topology BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m b k : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
variable {e : PaidIdentity K D m} {h H ν : ℝ}

/-- The actual flat summands and site routes returned by a whole epoch on the
specified family of arbitrary valued input packs. -/
structure SiteExpansion {I P : Type} [Fintype I] {bits : P → ℕ} {k b inputDepth outputDepth : ℕ}
    (hk : 0 < k) (input : Fin (k^b) → Pack D P bits K) {L : ℝ}
    (route : ∀ i, SiteRoutes (input i) I inputDepth L) (weight E : ℝ) where
  /-- Number of attained complete joint histograms. -/
  terms : ℕ
  /-- The physical site packs indexed by the attained histograms. -/
  pack : Fin terms → Pack D (Fin (k^b) × P) (fun z => bits z.2) K
  /-- The actual surviving site moves at the lower level. -/
  routes : ∀ j, SiteRoutes (pack j) I outputDepth L
  /-- All entries of the original formal tensor are preserved. -/
  tensor : ∀ x, (parallelPacks input).tensor x = ∑ j, (pack j).tensor x
  /-- The width and incidence of every individual returned network obey (6.1). -/
  bound : ∀ j, (routes j).potential weight / (k:ℝ)^b ≤
    maximumLeaf (b := b) hk id (fun i => (route i).potential weight)/2 +
      E * Fintype.card (I → Deck (inputDepth+1))

/-- The physically selected program for this cover level and external slot list.
It is fixed before the tuple of input circuits and their field entries. -/
structure SiteMachine (path : StagePath b e (Cube D) h H ν) (C : Fin b → ℕ)
    (last high : ℕ) (hk : 0 < k) (P : Type) (bits : P → ℕ) where
  /-- Actual public histogram tree with the prepared site predicate at every node. -/
  F : Program (B := fun i => (path.pattern i).Bin) e (fun j (p : path.State P bits k last high j) => p.val)
  /-- Each chosen physical motion has its geometric and variance measurements. -/
  measured : ∀ i c, Nonempty (PlacedStep.Measurements (F.step i c) hk H ν
    (path.pattern i).meanFactor (path.pattern i).motionFactor)
  /-- The record factor applies to this same motion and all its actual profile outputs. -/
  records : ∀ i c, (F.step i c).RecordFactor e (C i)
  /-- A stored output is literally the sewn network on the selected branch. -/
  stored : ∀ i c q, (F.advance i c q).val = (F.step i c).result e q

variable {path : StagePath b e (Cube D) h H ν} {C : Fin b → ℕ} {last high : ℕ} {hk : 0 < k}
variable (machine : SiteMachine path C last high hk P bits)

/-- One actual input tuple, its equality subdivision, every true joint histogram,
and the final physical site move on that histogram. -/
structure SiteExecution [Fintype P] {low : ℕ} {L : ℝ}
    (hh : 0 < h) (input : Fin (k^b) → Pack D P bits K) (route : ∀ i, SiteRoutes (input i) (Cube D) high L)
    (weight E A Cout : ℝ) (cap : ℕ) where
  /-- The actual leaf states installed on the recursively nested external labels. -/
  flat : Fin (k^b) → path.State P bits k last high 0
  /-- Each stored leaf is the true geodesic equality subdivision of this routed network. -/
  initialSites : ∀ i, InitialSites (flat i).val L hh
  /-- Underlying algebraic input networks match the given tuple entry by entry. -/
  originalPack : ∀ i, (initialSites i).pack = input i
  /-- Reindexing the depth of the given sites preserves even their actual integral routing data. -/
  originalRoutes : ∀ i, HEq (initialSites i).routes (route i)
  /-- The selected site motion on each true terminal histogram before flattening. -/
  out : ∀ i : machine.F.Hist flat, SiteOutput (machine.F.terminal flat i) low L A Cout cap
  /-- Equation (6.1) for these very motions and terminal branches. -/
  bound : ∀ i, (out i).routes.potential weight / (k:ℝ)^b ≤
    maximumLeaf hk id (fun j => (route j).potential weight)/2 + E*Fintype.card (Cube D → Deck (high+1))
  /-- Equality on the original external port tuple, for the same histograms. -/
  tensor : ∀ x, (parallelPacks input).tensor x =
    ∑ i : machine.F.Hist flat, (flattenPack b (machine.F.terminal flat i).pack).tensor x

namespace SiteExecution

variable [Fintype P] {low : ℕ} {L weight E A Cout : ℝ} {cap : ℕ} {hh : 0 < h}
variable {input : Fin (k^b) → Pack D P bits K} {route : ∀ i, SiteRoutes (input i) (Cube D) high L}
variable {machine} (run : SiteExecution (low := low) machine hh input route weight E A Cout cap)

/-- Row-major finite enumeration of the actual adaptive histograms. -/
noncomputable def enum := (Fintype.equivFin (machine.F.Hist run.flat)).symm

/-- Forget the internal profiles while retaining the exact flat output packs and routes. -/
noncomputable def expansion : SiteExpansion (outputDepth := low) hk input route weight E where
  terms := Fintype.card (machine.F.Hist run.flat)
  pack j := flattenPack b (machine.F.terminal run.flat (run.enum j)).pack
  routes j := (run.out (run.enum j)).routes.flatten
  tensor x := (run.tensor x).trans (run.enum.sum_comp (fun i => (flattenPack b (machine.F.terminal run.flat i).pack).tensor x)).symm
  bound j := run.bound (run.enum j)

end SiteExecution

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenExecutedEpoch.lean
section

/-!
# Uniform parameters and actual histories of the site-to-site epoch

One prepared schedule includes the number of rounds, the fan-in, all
relative site catalogs, the word cutoffs and the local record factors.
After fixing a deep level and an external port list, one selected program
serves all inputs. The numeric and tensor conclusions also hold for any
other program on that same schedule carrying the specified measurements,
record bounds and literal storage equalities.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Cover Epoch Epoch.Round Adaptive Packing Catalog Filter
open scoped Classical Topology BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The finite geometric and quantitative constants of one whole epoch. -/
structure SiteSchedule where
  /-- Public site move budget. -/
  budget : ℝ
  positiveBudget : 0 < budget
  /-- This budget includes the fixed routing generators in each factor. -/
  generators : ∀ s : Cube D → gamma 1, s ≠ 1 → (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) →
    s ∈ allowedMoves (Cube D) budget
  /-- Geodesic subdivision scale used throughout the epoch. -/
  radius : ℝ
  positiveRadius : 0 < radius
  smallRadius : radius ≤ 1/8
  /-- The chosen scale and tolerance in the crossing saving. -/
  savingScale : ℝ
  /-- Relative endpoint tolerance in the prepared charts. -/
  tolerance : ℝ
  /-- Number of K-way rounds and the common fan-in. -/
  rounds : ℕ
  positiveRounds : 0 < rounds
  /-- Number of child packs combined at each internal node. -/
  fanIn : ℕ
  atLeastTwo : 2 ≤ fanIn
  /-- The actual prepared relative catalog and motion table in each round. -/
  path : StagePath rounds e (Cube D) radius savingScale tolerance
  /-- Uniform per-child descriptor and expanded-load multipliers. -/
  factors : Fin rounds → ℕ
  /-- Word length reserved for final site rounding. -/
  last : ℕ
  /-- Final local record multiplier under that site motion. -/
  finalCap : ℕ
  /-- Multipliers for the final width and incidence concentration. -/
  finalWidth : ℝ
  /-- Factor for the final rounded incidence norm. -/
  finalConcentration : ℝ
  /-- Lower bound on the level at which the epoch may return its output. -/
  floor : ℕ
  /-- Potential weight and additive error per input tile. -/
  weight : ℝ
  positiveWeight : 0 < weight
  /-- Additive coefficient multiplying the number of input tiles. -/
  error : ℝ
  positiveError : 0 < error

namespace SiteSchedule

variable {e} (S : SiteSchedule e)

/-- A positive input count in each combining round. -/
theorem positiveFanIn : 0 < S.fanIn := Nat.lt_of_lt_of_le (by decide) S.atLeastTwo

/-- Total number of congruence levels used by this epoch. -/
def drop : ℕ := Levels.totalDrop (fun i => (S.path.pattern i).word) S.last

/-- The higher input level, given the lower output offset. -/
def inputLevel (d : ℕ) := d+1+S.drop

/-- The program type, fixed before specifying an actual input tuple. -/
abbrev Machine (d : ℕ) (P : Type) (bits : P → ℕ) :=
  SiteMachine S.path S.factors S.last (S.inputLevel d) S.positiveFanIn P bits

/-- The execution for the actual input tuple and this program, with its original and final site moves. -/
abbrev Execution {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (M : S.Machine d P bits)
    (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (S.inputLevel d) S.budget) :=
  SiteExecution (low := d+1) M S.positiveRadius input route S.weight S.error
    S.finalWidth S.finalConcentration S.finalCap

end SiteSchedule

/-- Uniform existence of the actual site programs and complete executions.
The arbitrary-program clause lets public reconstruction use its particular
admissible chosen motions and record-bearing program on this schedule. -/
theorem exists_site_executions (hm : 0 < m) :
    ∃ S : SiteSchedule e, ∀ d ≥ S.floor, ∀ (P : Type) [Fintype P] (bits : P → ℕ),
      Nonempty (S.Machine d P bits) ∧ ∀ (M : S.Machine d P bits)
      (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
      (route : ∀ i, SiteRoutes (input i) (Cube D) (S.inputLevel d) S.budget),
        Nonempty (S.Execution M input route) := by
  let I := Cube D
  obtain ⟨L,hL,hgen,ν,hν,H,hH,b,hb,close⟩ := actual_site_epoch (I := I) e hm
  obtain ⟨h,hh,hshort,prepare⟩ := exists_record_path e hm hH hν
  let initial := SiteRoutes.startingSites I L h
  obtain ⟨path,hpath,C,hC⟩ := prepare b initial
  obtain ⟨V,hV,fits⟩ := path.terminal_catalog (by linarith)
  obtain ⟨a,R,A,Cout,calibrate⟩ := close hh V hV
  obtain ⟨weight,hw,E,hE,k0⟩ := calibrate (fun i => (path.pattern i).Bin)
    (fun i => (path.pattern i).meanFactor) (fun i => (path.pattern i).motionFactor)
    (fun i => (path.pattern i).nonneg.1) (fun i => (path.pattern i).nonneg.2)
  obtain ⟨k,⟨hk,round⟩,hk2⟩ := (k0.and (eventually_ge_atTop 2)).exists
  obtain ⟨startFloor,leaves⟩ := path.initial_leaves (L := L) hh
  let word := fun i => (path.pattern i).word
  let drop := Levels.totalDrop word a
  let floor := max startFloor (∑ i, (path.pattern i).floor)
  let S : SiteSchedule e := ⟨L,hL,hgen,h,hh,hshort,H,ν,b,hb,k,hk2,path,C,a,R,A,Cout,floor,weight,hw,E,hE⟩
  refine ⟨S,?_⟩
  intro d hd P inst bits
  let high := d+1+drop
  have hhigh : path.threshold a 1 ≤ high := by
    change drop + (1 + ∑ i, (path.pattern i).floor) ≤ d+1+drop
    have hf : (∑ i, (path.pattern i).floor) ≤ d := (le_max_right ..).trans hd
    omega
  obtain ⟨F,measured,records,stored⟩ :=
    path.program_at_start_records (P := P) (bits := bits) C hC a 1 high hhigh hk
  refine ⟨⟨⟨F,measured,records,stored⟩⟩,?_⟩
  intro M input route
  obtain ⟨hs,_,hfloor⟩ := Levels.of_start word a 1 (fun i => (path.pattern i).floor) hhigh
  obtain ⟨flat,initialSites,orig,oldCost,oldRoutes⟩ := leaves (k := k) (bits := bits) weight a high hs
    (by dsimp [high]; have := (le_max_left startFloor _).trans hd; omega) hpath input route
  have hfinal : path.depths a high b + 1 = d+2+2*a := by
    change Levels.level word (high-drop) a b + 1 = _
    rw [Levels.finish]; dsimp [high]; omega
  let depth := path.depths a high
  let view := fun n (p : path.State P bits k a high n) => p.val
  have vol (i : Fin b) : (Fintype.card (I → Deck (depth (i.val+1)+1)) : ℝ) ≤ Fintype.card (I → Deck (high+1)) := by
    have hn := Levels.tiles_le_start word I (high-drop) a (i.val+1)
    rw [hs] at hn
    exact_mod_cast hn
  obtain ⟨out,pot,expand⟩ := round depth view M.F (Fintype.card (I → Deck (high+1))) (Nat.cast_nonneg _)
    vol M.measured d hfinal flat initialSites (fits a high M.F M.stored flat)
  refine ⟨{
    flat := flat
    initialSites := initialSites
    originalPack := orig
    originalRoutes := oldRoutes
    out := out
    bound := ?_
    tensor := ?_
  }⟩
  · intro i
    have he := pot i
    rw [funext oldCost] at he
    exact he
  · intro x
    have he := expand x
    rw [funext orig] at he
    exact he

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochRoundTrackedRecords.lean
section

/-!
# Installing actual records at every chosen histogram

Carry each box's inherited descriptor history and extra payload as part of
the physical state. Distinct occurrences of the same starting tensor may
carry different input records. The choice of physical step ignores these
extra fields and keeps the same measurement and record factor. Its successor
uses exactly the sewn record maps of that selected histogram.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open BorderVNP.Shortening BorderVNP.Shortening.Adaptive BorderVNP.Cover BorderVNP.Crossing Finset
open scoped Classical

attribute [local instance] portFintype

variable {I P : Type} [Fintype I] {D d : ℕ} {K : Type*} {bits : P → ℕ}

/-- Transfer record fields when the physical pack is stored with an equal representation. -/
def transferData {p y : PlacedPack D P bits K I d} (h : p = y) (data : RecordData p.pack.layout) :
    RecordData y.pack.layout := h ▸ data

/-- A relabelling by pack equality preserves every record-cap test. -/
theorem recordsWithin_transfer [Fintype P] {p y : PlacedPack D P bits K I d} (h : p = y)
    (data : RecordData p.pack.layout) (ex : Bool) (T : ℕ) :
    RecordsWithin y (transferData h data) ex T ↔ RecordsWithin p data ex T := by cases h; rfl

end Epoch.Round

namespace Shortening.Adaptive.Program

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round Finset
open scoped Classical

attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] [Fintype P] {bits : P → ℕ}
  {states : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {view : ∀ j, states j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
  {e : PaidIdentity K D m} (F : Program (B := B) e view)

/-- Literal storage of the computed physical result by the stage path. -/
def Direct : Prop := ∀ i c q, view (i.val+1) (F.advance i c q) = (F.step i c).result e q

/-- Refine each physical state by its actual retained public and expanded fields. -/
abbrev Tracked (view : ∀ j, states j → PlacedPack D (Port k P j) (width bits k j) K I (depth j))
    (j : ℕ) := Σ a : states j, RecordData (view j a).pack.layout

/-- The geometric view of a record-carrying state. -/
def trackedView (view : ∀ j, states j → PlacedPack D (Port k P j) (width bits k j) K I (depth j))
    (j : ℕ) (z : Tracked view j) := view j z.1

/-- For each chosen histogram, the new records are exactly the sewn prior and payload maps. -/
noncomputable def sewData (i : Fin b) (c : Fin k → Tracked view i.val) (q : (F.step i (fun j => (c j).1)).Index e) :
    RecordData ((F.step i (fun j => (c j).1)).result e q).pack.layout where
  prior := (F.step i (fun j => (c j).1)).resultPrior e q (fun j => (c j).2.prior)
  payload := (F.step i (fun j => (c j).1)).resultPayload e q (fun j => (c j).2.payload)

set_option maxHeartbeats 2000000 in
/-- The program that executes the very same measured steps and installs their sewn records. -/
noncomputable def withRecords (direct : F.Direct) : Program (B := B) e (trackedView view) where
  step i c := F.step i (fun j => (c j).1)
  advance i c q := ⟨F.advance i (fun j => (c j).1) q,
    transferData (direct i (fun j => (c j).1) q).symm (F.sewData i c q)⟩
  tensor i c q x := F.tensor i (fun j => (c j).1) q x
  length i c q := F.length i (fun j => (c j).1) q
  concentration i c q := F.concentration i (fun j => (c j).1) q

omit [Fintype P] in
/-- The additional data have no effect on the stored physical layout or local tensor. -/
theorem withRecords_direct (direct : F.Direct) : (F.withRecords direct).Direct :=
  fun i c q => direct i (fun j => (c j).1) q

/-- The actual record fields on the executed network at each reached history. -/
noncomputable def historyRecords (direct : F.Direct) (j : ℕ) (z : ((F.withRecords direct).system.layer j).Name) :
    RecordData ((F.withRecords direct).executed j z).pack.layout :=
  transferData ((F.withRecords direct).executed_eq_state (F.withRecords_direct direct) j z).symm
    (((F.withRecords direct).system.layer j).state z).2

set_option maxHeartbeats 2000000 in
/-- Each certified physical step gives the exact induction step on the installed records.
This applies to every initial record assignment and to both counting modes. -/
theorem historyRecords_step (direct : F.Direct) (hk : 0 < k) (C : Fin b → ℕ)
    (cert : ∀ i c, (F.step i c).RecordFactor e (C i)) (ex : Bool) (i : Fin b)
    (z : ((F.withRecords direct).system.layer (i.val+1)).Name) (T : ℕ)
    (hT : ∀ j, RecordsWithin ((F.withRecords direct).executed i.val (z.1 j))
      (F.historyRecords direct i.val (z.1 j)) ex T) :
    RecordsWithin ((F.withRecords direct).executed (i.val+1) z)
      (F.historyRecords direct (i.val+1) z) ex (C i*k*T) := by
  let G := F.withRecords direct
  let c (j : Fin k) := (G.system.layer i.val).state (z.1 j)
  let q : (F.step i (fun j => (c j).1)).Index e := z.2.2
  have hchild (j : Fin k) : RecordsWithin (view i.val (c j).1) (c j).2 ex T :=
    (recordsWithin_transfer _ _ _ _).mp (hT j)
  have hpos : 0 < T := (Nat.add_pos_left (by decide : 0 < 1) _).trans_le (hchild ⟨0,hk⟩ 1)
  have cap := cert i (fun j => (c j).1) q ex (fun j => (c j).2.prior) (fun j => (c j).2.payload) (T-1)
    (fun j t => by
      have ht := hchild j t
      have he : localRecords (view i.val (c j).1).pack.layout ex (c j).2.prior (c j).2.payload
          (fun v => productAddress (depth i.val) ((view i.val (c j).1).site v) = t) ≤ T-1 := by omega
      convert! he using 1)
  rw [show 1+(T-1) = T by omega] at cap
  apply (recordsWithin_transfer _ _ _ _).mpr
  change RecordsWithin (view (i.val+1) (F.advance i (fun j => (c j).1) q))
    (transferData (direct i (fun j => (c j).1) q).symm (F.sewData i c q)) ex _
  apply (recordsWithin_transfer _ _ _ _).mpr
  intro t
  have ht := cap t
  unfold PlacedStep.resultLocalRecords at ht
  dsimp only [sewData]
  let output := (F.step i (fun j => (c j).1)).result e q
  let counts (f : Fintype (Fin k × Port k P i.val)) := 1+@localRecords D _ f _ output.pack.layout ex
    (F.sewData i c q).prior (F.sewData i c q).payload (fun v => productTileName _ (output.site v) = t)
  have same := congrArg counts (Subsingleton.elim (portFintype (k := k) (P := P) (b := i.val+1))
    (instFintypeProd (Fin k) (Port k P i.val)))
  exact same.le.trans ht

end Shortening.Adaptive.Program

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochRoundReplay.lean
section

/-!
# Replaying the per-tile bound with arbitrary actual input records

Attach each original record field separately at its particular flat leaf.
The measured program operates on precisely these fields and installs each
histogram's sewn records. Its stage factors are those of the originally
selected steps, multiplied by the fixed fan-in.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive.Program

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round
open scoped Classical

attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] [Fintype P] {bits : P → ℕ}
  {states : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {view : ∀ j, states j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
  {e : PaidIdentity K D m} (F : Program (B := B) e view)

/-- Install the indicated input priors and payloads individually at all original flat leaves. -/
def trackedLeaves {L δ : ℝ} {hδ : 0 < δ} (flat : Fin (k^b) → states 0)
    (sites : ∀ i, InitialSites (view 0 (flat i)) L hδ) (input : ∀ i, RecordData (sites i).pack.layout) :
    Fin (k^b) → Tracked view 0 := fun i => ⟨flat i,(sites i).installedData (input i)⟩

set_option maxHeartbeats 2000000 in
/-- Both per-tile record assertions on the same physical histograms, with the per-stage
hypothesis exactly the record certificate supplied by the chosen program. -/
theorem replayed_record_bounds (direct : F.Direct) (hk : 0 < k) (C : Fin b → ℕ)
    (cert : ∀ i c, (F.step i c).RecordFactor e (C i)) {d : ℕ} {L δ A Cout : ℝ} {H : ℕ} {hδ : 0 < δ}
    (flat : Fin (k^b) → states 0) (sites : ∀ i, InitialSites (view 0 (flat i)) L hδ)
    (input : ∀ i, RecordData (sites i).pack.layout) (ex : Bool) (M : ℕ)
    (hM : ∀ i t, localRecords (sites i).pack.layout ex (input i).prior (input i).payload
      (fun v => reduceMove (depth 0) ((sites i).routes.origin v) = t) ≤ M) :
    let G := F.withRecords direct
    let leaf := trackedLeaves flat sites input
    let factor := epochRecordFactor I L δ (fun j => C j*k) H
    ∀ (out : ∀ i : G.Hist leaf, SiteOutput (G.terminal leaf i) d L A Cout H),
      (∀ j ≤ b, ∀ z : (G.system.layer j).Name, G.system.fromInputs (fun x => x ∈ Set.range leaf) j z →
        RecordsWithin (G.executed j z) (F.historyRecords direct j z) ex (factor*(1+M))) ∧
      ∀ i : G.Hist leaf,
        let z := (G.system.histories b le_rfl (leavesEquiv k (Tracked view 0) b leaf)).term i
        let r := F.historyRecords direct b z
        ∀ t, 1+localRecords (flattenPack b (G.terminal leaf i).pack).layout ex r.prior r.payload
          (fun v => reduceMove d ((out i).routes.flatten.origin v) = t) ≤ factor*(1+M) := by
  intro G leaf factor out
  apply epoch_record_bounds G leaf sites input (F.historyRecords direct) _ ex M hM (fun j => C j*k) _ out
  · intro i
    rfl
  · exact F.historyRecords_step direct hk C cert ex

end Shortening.Adaptive.Program

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochRoundRecordEquiv.lean
section

/-!
# Exact agreement of physical and record-carrying histograms

The original and decorated programs have one-to-one public histograms.
At each node the child correspondence merely transports the selector index
through equality of the actual child tuple. Consequently the original and
decorated physical layouts agree on the corresponding history.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive.Program

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Packing BorderVNP.Epoch.Round
open scoped Classical

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] {bits : P → ℕ}
  {states : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {view : ∀ j, states j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
  {e : PaidIdentity K D m} (F : Program (B := B) e view) (direct : F.Direct)

/-- Original and record-carrying histories with the exact same underlying state. -/
structure RecordMatch (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → states 0)
    (tracked : Fin (k^n) → Tracked view 0) where
  /-- A bijection of the attained joint profile choices. -/
  index : (F.system.histories n hn (leavesEquiv k _ n flat)).Index ≃
    ((F.withRecords direct).system.histories n hn (leavesEquiv k _ n tracked)).Index
  /-- Forgetting the carried records recovers the same physical state. -/
  stored : ∀ i, (((F.withRecords direct).system.layer n).state
    (((F.withRecords direct).system.histories n hn (leavesEquiv k _ n tracked)).term (index i))).1 =
    (F.system.layer n).state ((F.system.histories n hn (leavesEquiv k _ n flat)).term i)

private theorem advance_cast (i : Fin b) {c u : Fin k → states i.val} (h : c = u)
    (q : (F.step i c).Index e) :
    F.advance i u ((Equiv.cast (congrArg (fun a => (F.step i a).Index e) h)) q) = F.advance i c q := by
  cases h; rfl

set_option maxHeartbeats 2500000 in
/-- Bijection from the given flat input tuple's actual histogram tree to the same histogram
tree with record fields carried separately at each input occurrence. -/
noncomputable def matchRecords : ∀ (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → states 0)
    (tracked : Fin (k^n) → Tracked view 0), (∀ i, (tracked i).1 = flat i) → F.RecordMatch direct n hn flat tracked
  | 0, _, flat, tracked, h => ⟨Equiv.refl _,fun _ => h 0⟩
  | n+1, hn, flat, tracked, h => by
    let j : Fin b := ⟨n,by omega⟩
    let G := F.withRecords direct
    let old (i : Fin k) := F.system.histories n (by omega)
      (leavesEquiv k _ n (fun x => flat (copyIndex k n (i,x))))
    let fresh (i : Fin k) := G.system.histories n (by omega)
      (leavesEquiv k _ n (fun x => tracked (copyIndex k n (i,x))))
    let sub (i : Fin k) := matchRecords n (by omega) (fun x => flat (copyIndex k n (i,x)))
      (fun x => tracked (copyIndex k n (i,x))) (fun x => h _)
    let tuple : (∀ i, (old i).Index) ≃ (∀ i, (fresh i).Index) := Equiv.piCongrRight (fun i => (sub i).index)
    let c (x : ∀ i, (old i).Index) (i : Fin k) := (F.system.layer n).state ((old i).term (x i))
    let u (y : ∀ i, (fresh i).Index) (i : Fin k) := ((G.system.layer n).state ((fresh i).term (y i))).1
    have ha (x : ∀ i, (old i).Index) : c x = u (tuple x) := funext (fun i => ((sub i).stored (x i)).symm)
    let fiber (x : ∀ i, (old i).Index) : (F.step j (c x)).Index e ≃ (F.step j (u (tuple x))).Index e :=
      Equiv.cast (congrArg (fun a => (F.step j a).Index e) (ha x))
    let whole : (Σ x : ∀ i, (old i).Index, (F.step j (c x)).Index e) ≃
        (Σ y : ∀ i, (fresh i).Index, (F.step j (u y)).Index e) := Equiv.sigmaCongr tuple fiber
    refine ⟨whole,?_⟩
    rintro ⟨x,q⟩
    exact F.advance_cast j (ha x) q

/-- The actual executed network is equal on corresponding histograms at every stage. -/
theorem executed_match {n : ℕ} {hn : n ≤ b} {flat : Fin (k^n) → states 0} {tracked : Fin (k^n) → Tracked view 0}
    (matchR : F.RecordMatch direct n hn flat tracked)
    (i : (F.system.histories n hn (leavesEquiv k _ n flat)).Index) :
    (F.withRecords direct).executed n (((F.withRecords direct).system.histories n hn
      (leavesEquiv k _ n tracked)).term (matchR.index i)) =
      F.executed n ((F.system.histories n hn (leavesEquiv k _ n flat)).term i) := by
  rw [(F.withRecords direct).executed_eq_state (F.withRecords_direct direct),F.executed_eq_state direct]
  exact congrArg (view n) (matchR.stored i)

/-- At the final depth, corresponding original and decorated histogram outputs are the
same physical pack, including all site and tensor data. -/
theorem terminal_match {flat : Fin (k^b) → states 0} {tracked : Fin (k^b) → Tracked view 0}
    (matchR : F.RecordMatch direct b le_rfl flat tracked) (i : F.Hist flat) :
    (F.withRecords direct).terminal tracked (matchR.index i) = F.terminal flat i := by
  exact F.executed_match direct matchR i

end Shortening.Adaptive.Program

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochRoundExecutionRecords.lean
section

/-!
# Record fields on the original enumeration of a site execution

Run the actual inherited record maps through the same selected physical
program and transport them back along the bijection of attained histograms.
Each ordinal of the ordinary flat tensor expansion receives its own retained
prior and payload maps, with one factor uniform over the cover level and all
input fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SiteExecution

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round Adaptive
open scoped Classical BorderVNP.Epoch.Cube

attribute [local instance] portFintype

variable {D m b k : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} [Fintype P] {bits : P → ℕ}
  {e : PaidIdentity K D m} {h H ν : ℝ} {path : StagePath b e (Cube D) h H ν} {C : Fin b → ℕ}
  {last high : ℕ} {hk : 0 < k} {machine : SiteMachine path C last high hk P bits}
  {low : ℕ} {L weight E A Cout : ℝ} {hh : 0 < h} {cap : ℕ}
  {input : Fin (k^b) → Pack D P bits K} {route : ∀ i, SiteRoutes (input i) (Cube D) high L}
  (run : SiteExecution (low := low) machine hh input route weight E A Cout cap)

/-- Input records on the actual site pack supplied to subdivision. -/
def originalData (fields : ∀ i, RecordData (input i).layout) (i : Fin (k^b)) :
    RecordData (run.initialSites i).pack.layout :=
  cast (congrArg (fun p : Pack D P bits K => RecordData p.layout) (run.originalPack i).symm) (fields i)

/-- Record-carrying leaves corresponding to the actual original input occurrences. -/
noncomputable def recordLeaves (fields : ∀ i, RecordData (input i).layout) :=
  Program.trackedLeaves (view := fun j (p : path.State P bits k last high j) => p.val) run.flat run.initialSites (run.originalData fields)

/-- The exact original-to-decorated ordinal correspondence for this input execution. -/
noncomputable def recordMatch (fields : ∀ i, RecordData (input i).layout) :=
  machine.F.matchRecords machine.stored b le_rfl run.flat (run.recordLeaves fields) (fun _ => rfl)

/-- Retained fields on the original, unflattened network at a specified true terminal profile. -/
noncomputable def terminalRecords (fields : ∀ i, RecordData (input i).layout) (i : machine.F.Hist run.flat) :
    RecordData (machine.F.terminal run.flat i).pack.layout :=
  let G := machine.F.withRecords machine.stored
  let leaf := run.recordLeaves fields
  let r := run.recordMatch fields
  let z := (G.system.histories b le_rfl (leavesEquiv k _ b leaf)).term (r.index i)
  transferData (machine.F.terminal_match machine.stored r i) (machine.F.historyRecords machine.stored b z)

/-- Concrete inherited histories and payloads on the original flat summand indexed by `j`. -/
noncomputable def expansionRecords (fields : ∀ i, RecordData (input i).layout) (j : Fin run.expansion.terms) :
    RecordData (run.expansion.pack j).layout :=
  ⟨(run.terminalRecords fields (run.enum j)).prior,(run.terminalRecords fields (run.enum j)).payload⟩

/-- The exact input metadata meet the same cap on the realized leaf sites. -/
theorem originalData_bound (hdepth : path.depths last high 0 = high)
    (fields : ∀ i, RecordData (input i).layout) (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove high ((route i).origin v) = t) ≤ M) :
    ∀ i t, @localRecords D (Port k P 0) (portFintype (P := P)) (width bits k 0) (run.initialSites i).pack.layout
      ex (run.originalData fields i).prior (run.originalData fields i).payload
      (fun v => reduceMove (path.depths last high 0) ((run.initialSites i).routes.origin v) = t) ≤ M := by
  intro i
  exact RecordData.transfer_site_cap hdepth (run.originalPack i) (run.originalRoutes i) (fields i) ex M
    (fun t => by
      have heq : (portFintype (P := P) (k := k) (b := 0) : Fintype P) = ‹Fintype P› := Subsingleton.elim _ _
      change @localRecords D P (portFintype (P := P) (k := k) (b := 0)) bits (input i).layout ex
        (fields i).prior (fields i).payload (fun v => reduceMove high ((route i).origin v) = t) ≤ M
      rw [heq]; exact hm i t)

set_option maxHeartbeats 2500000 in
/-- The actual retained records of every original expansion summand obey the single
schedule-dependent cap, for each counting mode and for arbitrary input metadata. -/
theorem expansionRecords_bound (hdepth : path.depths last high 0 = high)
    (fields : ∀ i, RecordData (input i).layout) (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove high ((route i).origin v) = t) ≤ M) :
    ∀ (j : Fin run.expansion.terms) t,
      1+localRecords (run.expansion.pack j).layout ex (run.expansionRecords fields j).prior
        (run.expansionRecords fields j).payload (fun v => reduceMove low ((run.expansion.routes j).origin v) = t) ≤
        epochRecordFactor (Cube D) L h (fun u => C u*k) cap*(1+M) := by
  let G := machine.F.withRecords machine.stored
  let leaf := run.recordLeaves fields
  let data := machine.F.historyRecords machine.stored
  let R := run.recordMatch fields
  have start (i : Fin (k^b)) : data 0 (leaf i) = (run.initialSites i).installedData (run.originalData fields i) := rfl
  have initial := run.originalData_bound hdepth fields ex M hm
  have step := machine.F.historyRecords_step machine.stored hk C machine.records ex
  have all := record_tree G leaf run.initialSites (run.originalData fields) data start ex M initial (fun u => C u*k) step
  let B := 1+∑ u, C u*k
  let init := (1+3*Fintype.card (Option (allowedMoves (Cube D) L) × Fin (hopCount L h)))*(1+M)
  have hT : 0 < B^b*init := by dsimp only [B,init]; positivity
  intro j t
  let i := run.enum j
  let z := (G.system.histories b le_rfl (leavesEquiv k _ b leaf)).term (R.index i)
  have hz := G.system.fromInputs_histories (fun a => a ∈ Set.range leaf) b le_rfl
    (leavesEquiv k _ b leaf) (allLeaves_of_flat _ b leaf (fun u => ⟨u,rfl⟩)) (R.index i)
  have hc : RecordsWithin (machine.F.terminal run.flat i) (run.terminalRecords fields i) ex (B^b*init) :=
    (recordsWithin_transfer (machine.F.terminal_match machine.stored R i) (data b z) ex (B^b*init)).mpr
      (all b le_rfl z hz)
  have bound := flat_output_record_bound (machine.F.terminal run.flat i) (run.out i)
    (run.terminalRecords fields i) ex hT hc t
  apply bound.trans_eq
  unfold epochRecordFactor
  dsimp only [B,init]
  ring

end Shortening.SiteExecution

namespace Shortening.SiteSchedule

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round Adaptive
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The per-tile multiplier of the fixed site schedule, independent of the execution,
the cover depth, the external slots and the original pack fields. -/
noncomputable def recordFactor : ℕ := epochRecordFactor (Cube D) S.budget S.radius
  (fun i => S.factors i*S.fanIn) S.finalCap

/-- The level of the first physical stage is the prescribed input level of this schedule. -/
theorem depths_inputLevel (d : ℕ) : S.path.depths S.last (S.inputLevel d) 0 = S.inputLevel d := by
  unfold Adaptive.StagePath.depths
  rw [Levels.start]
  unfold inputLevel drop
  omega

/-- The actual schedule's record certificate on its original enumeration of all the flat
site summands. Both descriptor and expanded bounds use the identical input field maps,
record factor and histogram-to-layout assignment. -/
theorem recordCertificate {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Mch : S.Machine d P bits}
    {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    {route : ∀ i, SiteRoutes (input i) (Cube D) (S.inputLevel d) S.budget} (run : S.Execution Mch input route)
    (fields : ∀ i, RecordData (input i).layout) (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.inputLevel d) ((route i).origin v) = t) ≤ M) :
    ∀ (j : Fin run.expansion.terms) t, 1+localRecords (run.expansion.pack j).layout ex
      (run.expansionRecords fields j).prior (run.expansionRecords fields j).payload
      (fun v => reduceMove (d+1) ((run.expansion.routes j).origin v) = t) ≤ S.recordFactor*(1+M) := by
  exact run.expansionRecords_bound (S.depths_inputLevel d) fields ex M hm

end Shortening.SiteSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSiteEpochs.lean
section

/-!
# Repeated physical shortening at decreasing cover depths

Each outer node applies the same physical site-epoch construction to the
networks selected at its children. Its local choice is a valid histogram
of that particular run. The bottom pack may use the repeated-width public
grid and its exact private table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PhysicalEpochs

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Finset
open scoped Classical
attribute [local instance] portFintype

variable {D : ℕ} {K : Type*} [Field K]

/-- The tile count is independent of which finite enumeration of the product
deck was used by the physical epoch. -/
theorem card_eq_sites (I : Type*) [Fintype I] (d : ℕ) (f : Fintype (I → Deck (d+1))) :
    @Fintype.card _ f = CoverScale.sites I d := by
  unfold CoverScale.sites
  simp only [← Nat.card_eq_fintype_card]

/-- Fixed data of a physical shortening epoch, including the chosen joint
histogram expansion for every actual input on every sufficiently deep cover. -/
structure Factory (D : ℕ) (K : Type*) [Field K] where
  /-- Maximum length of an integral site move. -/
  L : ℝ
  /-- The site length bound is positive. -/
  hL : 0 < L
  /-- Single-coordinate public routing letters are allowed site moves. -/
  generators : ∀ s : Cube D → gamma 1, s ≠ 1 →
    (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) → s ∈ allowedMoves (Cube D) L
  /-- Inner stages in one epoch. -/
  stages : ℕ
  /-- The epoch contains a positive number of stages. -/
  stages_pos : 0 < stages
  /-- Number of packs entering each inner combining step. -/
  k : ℕ
  /-- Each inner step combines at least two packs. -/
  k_two : 2 ≤ k
  /-- Congruence levels consumed by an entire epoch. -/
  drop : ℕ
  /-- Lower threshold for the output depth less one. -/
  floor : ℕ
  /-- Coefficient of site incidence in the potential. -/
  weight : ℝ
  /-- The coefficient of incidence is positive. -/
  weight_pos : 0 < weight
  /-- Additive loss per tile in (6.1). -/
  E : ℝ
  /-- The additive coefficient is positive. -/
  E_pos : 0 < E
  /-- The concrete physical summands on the flattened ports of this input. -/
  choose : ∀ d ≥ floor, ∀ {P : Type} [Fintype P] {bits : P → ℕ}
    (input : Fin (k^stages) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (d+1+drop) L),
    SiteExpansion (outputDepth := d+1) (show 0 < k by omega) input route weight E

namespace Factory

/-- Use the specified machines, fixed independently of their child tuples,
and the actual executions of those machines. Every output and its enumeration
are definitionally the projection of this same execution. -/
noncomputable def ofSchedule [NeZero D] {m : ℕ} {e : PaidIdentity K D m} (S : SiteSchedule e)
    (machine : ∀ d ≥ S.floor, ∀ (P : Type) [Fintype P] (bits : P → ℕ), S.Machine d P bits)
    (run : ∀ d (hd : d ≥ S.floor) (P : Type) [Fintype P] (bits : P → ℕ)
      (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
      (route : ∀ i, SiteRoutes (input i) (Cube D) (S.inputLevel d) S.budget),
      S.Execution (machine d hd P bits) input route) : Factory D K where
  L := S.budget
  hL := S.positiveBudget
  generators := S.generators
  stages := S.rounds
  stages_pos := S.positiveRounds
  k := S.fanIn
  k_two := S.atLeastTwo
  drop := S.drop
  floor := S.floor
  weight := S.weight
  weight_pos := S.positiveWeight
  E := S.error
  E_pos := S.positiveError
  choose d hd _ _ _ input route := (run d hd _ _ input route).expansion

variable (F : Factory D K)

/-- Outer fan-in, fixed before the first pack. -/
abbrev fan := F.k ^ F.stages

/-- Physical depth after exactly this many completed epochs. -/
def depth (start t : ℕ) := start - F.drop*t

/-- An actual valued network and its integral site routes at this depth. -/
structure State {P : Type} (bits : P → ℕ) (start t : ℕ) where
  /-- A pack on all its original copy-indexed free slots. -/
  pack : Pack D (Port F.fan P t) (width bits F.fan t) K
  /-- Physical origin of every vertex and allowed move of every charged cable. -/
  route : SiteRoutes pack (Cube D) (F.depth start t) F.L

variable {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ}
variable (deep : F.floor + 1 + F.drop*T ≤ start)

include deep in
/-- Consecutive routed levels agree with the exact level loss in the epoch. -/
theorem levels {t : ℕ} (ht : t < T) :
    let low := F.depth start (t+1) - 1
    F.floor ≤ low ∧ low + 1 = F.depth start (t+1) ∧
      low + 1 + F.drop = F.depth start t := by
  have ht' := Nat.mul_le_mul_left F.drop (Nat.succ_le_of_lt ht)
  dsimp [depth]
  rw [Nat.mul_succ] at ht' ⊢
  omega

/-- The expansion of this tuple, on the level required by the one-epoch theorem. -/
noncomputable def output {t : ℕ} (ht : t < T) (c : Fin F.fan → F.State bits start t) :=
  F.choose (F.depth start (t+1)-1) (F.levels deep ht).1 (fun i => (c i).pack)
    (fun i => reindexRoutes (F.levels deep ht).2.2.symm (c i).route)

/-- One node of the outer tree on its real histograms. Beyond the last level
there are no further choices. -/
noncomputable def epoch (t : ℕ) (c : Fin F.fan → F.State bits start t) :
    ProfileSum (F.State bits start (t+1)) :=
  if ht : t < T then
    let H := F.output deep ht c
    ⟨Fin H.terms,inferInstance,fun j => ⟨H.pack j,reindexRoutes (F.levels deep ht).2.1 (H.routes j)⟩⟩
  else ⟨Empty,inferInstance,Empty.elim⟩

/-- The complete dependent history retains all physical routes of the final branch. -/
noncomputable def histories (bottom : F.State bits start 0) (t : ℕ) :=
  packHistory bottom (F.epoch deep) t

private theorem epoch_tensor {t : ℕ} (ht : t < T) (c : Fin F.fan → F.State bits start t)
    (x : Ports (width bits F.fan (t+1))) :
    (parallelPacks fun i => (c i).pack).tensor x = ∑ j, ((F.epoch deep t c).term j).pack.tensor x := by
  let H := F.output deep ht c
  let Z : ProfileSum (F.State bits start (t+1)) :=
    ⟨Fin H.terms,inferInstance,fun j => ⟨H.pack j,reindexRoutes (F.levels deep ht).2.1 (H.routes j)⟩⟩
  have he : F.epoch deep t c = Z := dite_eq_left ht
  exact (H.tensor x).trans (congrArg (fun (s : ProfileSum (F.State bits start (t+1))) =>
    ∑ j : s.Index, (s.term j).pack.tensor x) he.symm)

/-- Independent copies of the bottom tensor on the nested free slots. The
bottom slots may each encode a whole interval shared across its copies. -/
def copies (original : Pack D P bits K) : (t : ℕ) → Pack D (Port F.fan P t) (width bits F.fan t) K
  | 0 => original
  | t+1 => parallelPacks (fun _ : Fin F.fan => copies original t)

/-- Summing the physically selected outputs gives the original product tensor
on every exterior bit assignment. The bottom tensor may be represented by a
single grid of repeated-width channels. -/
theorem histories_tensor (original : Pack D P bits K) (bottom : F.State bits start 0)
    (base : bottom.pack.tensor = original.tensor)
    (t : ℕ) (ht : t ≤ T) (x : Ports (width bits F.fan t)) :
    (F.copies original t).tensor x =
      ∑ j, ((F.histories deep bottom t).term j).pack.tensor x := by
  classical
  induction t with
  | zero =>
    change original.tensor x = ∑ _ : PUnit, bottom.pack.tensor x
    rw [Fintype.sum_unique, base]
  | succ t ih =>
    let H := F.histories deep bottom t
    let source := F.copies original t
    change (parallelPacks fun _ : Fin F.fan => source).tensor x = _
    rw [show (parallelPacks fun _ : Fin F.fan => source).tensor x =
      ∏ i : Fin F.fan, source.tensor (fun p => x (i,p)) from
      Network.parallel_value (fun _ : Fin F.fan => source.layout) (fun _ => source.table) x]
    trans ∏ i : Fin F.fan, ∑ j : H.Index, (H.term j).pack.tensor (fun p => x (i,p))
    · exact prod_congr rfl fun i _ => ih (by omega) (fun p => x (i,p))
    rw [Fintype.prod_sum]
    change _ = ∑ j : Σ c : Fin F.fan → H.Index, (F.epoch deep t fun i => H.term (c i)).Index, _
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro c _
    exact (Network.parallel_value (fun i => (H.term (c i)).pack.layout)
      (fun i => (H.term (c i)).pack.table) x).symm.trans
        (F.epoch_tensor deep (Nat.lt_of_succ_le ht) (fun i => H.term (c i)) x)

/-- The same sum holds after reconnecting the physical links, external pins
or any other exterior tensor. -/
theorem histories_sewn (original : Pack D P bits K) (bottom : F.State bits start 0)
    (base : bottom.pack.tensor = original.tensor)
    (t : ℕ) (ht : t ≤ T) {Q : Type*} {free : Q → ℕ}
    (outside : Network D (Q ⊕ Port F.fan P t) (Sum.elim free (width bits F.fan t)))
    (outer : outside.Tables K) (x : Ports free) :
    let source := F.copies original t
    let H := F.histories deep bottom t
    (outside.sew source.layout).value (outside.sewTables source.layout outer source.table) x =
      ∑ j, (outside.sew (H.term j).pack.layout).value
        (outside.sewTables (H.term j).pack.layout outer (H.term j).pack.table) x :=
  Network.value_sew_sum outside outer _ _ _ _ (F.histories_tensor deep original bottom base t ht) x

end Factory

/-- The paid crossing identity supplies one schedule and genuine physical
executions for every level, slot list and field-valued input tuple. -/
theorem nonempty_factory [NeZero D] {m : ℕ} (e : PaidIdentity K D m) (hm : 0 < m) :
    Nonempty (Factory D K) := by
  obtain ⟨S,h⟩ := exists_site_executions e hm
  let M (d : ℕ) (hd : d ≥ S.floor) (P : Type) [Fintype P] (bits : P → ℕ) :=
    (h d hd P bits).1.some
  exact ⟨Factory.ofSchedule S M (fun d hd P _ bits input route =>
    ((h d hd P bits).2 (M d hd P bits) input route).some)⟩

end Packing.PhysicalEpochs

end BorderVNP
end Computability
end OAI

end
