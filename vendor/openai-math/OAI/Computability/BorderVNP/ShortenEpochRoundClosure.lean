-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.ShortenPreparedMean
import OAI.Computability.BorderVNP.DiagonalTaggedHistoryStorage
import OAI.Computability.BorderVNP.DiagonalPayloadBound
import OAI.Computability.BorderVNP.ShortenEpochSampleMean
import OAI.Computability.BorderVNP.BranchCurveDimension
import OAI.Computability.BorderVNP.BranchChart

-- OAI/Computability/BorderVNP/ShortenPreparedChildren.lean
section

/-!
# Charging and reindexing the actual children of a combining step

Coincident charged cables contribute zero length and do not enter the
midpoint census. They remain in the child layout. The slight reindexing of
the congruence level puts the same child sites at the domain of the chosen
whole-pack motion.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing Epoch Cover Cover.Frame Hecke Framed Packing PackMotions CombiningStep
open scoped Classical

variable {I : Type} [Fintype I]

/-- Transport a product surface through an equality of integer level names. -/
def levelCast {d l : ℕ} (hd : d = l) (x : SurfaceHost I d) : SurfaceHost I l := hd ▸ x

/-- Such reindexing preserves all actual distances. -/
theorem levelCast_dist {d l : ℕ} (hd : d = l) (x y : SurfaceHost I d) :
    dist (levelCast hd x) (levelCast hd y) = dist x y := by cases hd; rfl

variable {D d n k m : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}

/-- Positive-length charged cables are the active wires for motion and direction bins. -/
noncomputable def PlacedPack.active (p : PlacedPack D P bits K I d) (e : p.pack.layout.Edge) : Bool :=
  p.charged e && decide (p.site (p.pack.layout.src e) ≠ p.site (p.pack.layout.dst e))

/-- An active cable is charged and has distinct endpoints. -/
theorem PlacedPack.active_iff (p : PlacedPack D P bits K I d) (e : p.pack.layout.Edge) :
    p.active e = true ↔ p.charged e = true ∧ p.site (p.pack.layout.src e) ≠ p.site (p.pack.layout.dst e) := by
  simp only [active,Bool.and_eq_true,decide_eq_true_eq]

namespace PreparedBins

variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
variable (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))

/-- Sites of the child at the equal domain level of the whole-pack motion. -/
def childSites (i : Fin k) (v : (child i).pack.layout.Site) : SurfaceHost (Cube D) ((d+1)+2*n) :=
  levelCast (Nat.add_right_comm d (2*n) 1) ((child i).site v)

/-- Transporting the chosen labels does not change their type or their integral carry. -/
noncomputable def Labels.transport {a l : ℕ} {input : Fin k → Pack D P bits K}
    {active : ∀ i, (input i).layout.Edge → Bool} {sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) a}
    (L : Labels B input active sites) (hl : a = l) :
    Labels B input active (fun i v => levelCast hl (sites i v)) := by cases hl; exact L

/-- Every physically prepared child has actual integral lifts for its active cables. -/
theorem exists_childLabels
    (sitesMem : ∀ i v, Catalog.relative (d+2*n) ((child i).site v) ∈ S)
    (short : ∀ i e, (child i).charged e = true →
      dist ((child i).site ((child i).pack.layout.src e)) ((child i).site ((child i).pack.layout.dst e)) ≤ 2*h) :
    Nonempty (Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child)) := by
  obtain ⟨L⟩ := B.exists_labels (fun i => (child i).pack) (fun i => (child i).active) (fun i => (child i).site)
    sitesMem (fun w => ((child w.1).active_iff _ |>.mp w.2.property).2)
    (fun w => short w.1 w.2.val (((child w.1).active_iff _).mp w.2.property).1)
  exact ⟨L.transport _ (Nat.add_right_comm d (2*n) 1)⟩

variable [NeZero D]
variable (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
variable (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)

/-- The physical step built on the actual sorted sample tags. -/
noncomputable def placedStep
    (g : Placement (m := m) (parallelPacks fun i => (child i).pack)
      (jointBin (fun i => (child i).pack)
        (B.tag (d := d+1) (n := n) (fun i => (child i).pack) (fun i => (child i).active) L.kind L.lift) ω)
      (CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart) (Cube D) (SurfaceHost (Cube D) (d+1))) :
    PlacedStep m B.Bin d child := ⟨_,_,fun _ => true,g⟩

/-- Physical placement preserves length cablewise, including coincident and
inactive retained cables. The tag determines the correct listed radius. -/
theorem keeps_length
    (g : Placement (m := m) (parallelPacks fun i => (child i).pack)
      (jointBin (fun i => (child i).pack)
        (B.tag (d := d+1) (n := n) (fun i => (child i).pack) (fun i => (child i).active) L.kind L.lift) ω)
      (CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart) (Cube D) (SurfaceHost (Cube D) (d+1)))
    (hchart : g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart) :
    (B.placedStep child L ω g).KeepsLength := by
  intro i c
  let p := child i
  by_cases hc : p.active c = true
  · let w : Active (fun i => (child i).pack) (fun i => (child i).active) := ⟨i,c,hc⟩
    let a := sampleAddress (fun i => (child i).pack) (fun i => (child i).active) (fun w => speed (L.kind w).val)
      (fun w x => (⟨L.kind w,(B.chart (L.kind w)).code x⟩ : B.Bin))
      (fun w => sourceFrame (L.kind w).val (L.lift w)) (fun w => movedCarry (L.kind w).val (L.lift w))
      w (ω i)
    have hb : (B.placedStep child L ω g).bin ⟨i,c⟩ = some a := by
      change (if ht : p.active c then some _ else none) = _
      rw [dite_eq_left hc]
    simp only [hb, Option.isSome_some, ite_true]
    rw [ite_eq_left ((p.active_iff c).mp hc).1]
    have he := g.bin_length ⟨i,c⟩ a hb
    rw [hchart] at he
    have hold := L.length w
    rw [show dist (childSites child w.1 ((child w.1).pack.layout.src w.2.val))
        (childSites child w.1 ((child w.1).pack.layout.dst w.2.val)) = _ from levelCast_dist _ _ _] at hold
    exact he.trans hold.symm
  · have hb : (B.placedStep child L ω g).bin ⟨i,c⟩ = none := by
      change (if ht : p.active c then some _ else none) = _
      rw [dite_eq_right hc]
    simp only [hb, Option.isSome_none, Bool.false_eq_true, ite_false]
    by_cases hcharged : p.charged c = true
    · have he : p.site (p.pack.layout.src c) = p.site (p.pack.layout.dst c) := by
        by_contra hne; exact hc ((p.active_iff c).mpr ⟨hcharged,hne⟩)
      rw [ite_eq_left hcharged,he,dist_self]
    · rw [ite_eq_right hcharged]

end PreparedBins
end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPreparedCatalog.lean
section

/-!
# The finite successor catalog of the sampled physical children

The next relative site set depends on the word cutoff, the canonical seed
charts and the paid identity. It is valid for every input pack and every
attained joint histogram at every level. All output wires satisfy the same
short-wire cap used to construct the input charts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Cover Cover.Frame Hecke Epoch Framed Crossing PackMotions CombiningStep Packing
open scoped Classical

variable {D m d n k : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

/-- The prepared bins determine the relative sites for the following round before
the level, fan-in, children or selector values are specified. -/
noncomputable def successorSites (n : ℕ) (e : PaidIdentity K D m) : Finset (HyperbolicHost (Cube D)) :=
  (publicPattern (fun t : B.types => t.val.radius) B.chart n).nextSites e S

variable (child : Fin k → PlacedPack D P bits K (Cube D) (d+2*n))
    (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites child))
    (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n)
    (g : Placement (m := m) (parallelPacks fun i => (child i).pack)
      (jointBin (fun i => (child i).pack)
        (B.tag (d := d+1) (n := n) (fun i => (child i).pack) (fun i => (child i).active) L.kind L.lift) ω)
      (CanonicalPlacement.perm (fun t : B.types => t.val.radius) B.chart) (Cube D) (SurfaceHost (Cube D) (d+1)))

private theorem cast_projection {I : Type} {a l : ℕ} (hl : a = l) (x : HyperbolicHost I) :
    levelCast hl (productProjection a x) = productProjection l x := by cases hl; rfl

private theorem result_bounds {a l k : ℕ} {I : Type} [Fintype I] [inst : DecidableEq I] {A : Type} [Fintype A]
    (children : Fin k → PlacedPack D P bits K I l)
    (s : PlacedStep m A a children) (e : PaidIdentity K D m) (q : s.Index e)
    (next : Finset (HyperbolicHost I)) (cap : ℝ) :
    let p := parallelPacks (fun i => (children i).pack)
    let N := physical p s.bin s.perm e s.positive q
    let site := s.placed.postSites p s.bin s.perm e s.positive q
    (∀ v : N.Site, Catalog.relative a (site v) ∈ next) →
    (∀ c : N.Edge, postMask p s.bin s.perm e s.positive q c = true →
      dist (site (N.src c)) (site (N.dst c)) ≤ cap) →
    let out := s.result e q
    (∀ v, Catalog.relative a (out.site v) ∈ next) ∧
      ∀ c, out.charged c = true → dist (out.site (out.pack.layout.src c)) (out.site (out.pack.layout.dst c)) ≤ cap := by
  have he : inst = (fun _ _ => Classical.propDecidable _) := Subsingleton.elim _ _
  subst inst
  intro p N site sites lens out
  dsimp only [out,PlacedStep.result,CombiningStep.output,seedOutput]
  dsimp only [site,N,p,physical,sewnProfile] at sites lens
  exact ⟨sites,lens⟩

set_option maxHeartbeats 1600000 in
/-- The finite catalog and fixed length cap of every physical output of the prepared step. -/
theorem result_catalog (e : PaidIdentity K D m)
    (sitesMem : ∀ i v, Catalog.relative (d+2*n) ((child i).site v) ∈ S)
    (hold : g.old = movedOld (fun i => (child i).pack) ω (childSites child))
    (hchart : g.chart = CanonicalPlacement.chart (fun t : B.types => t.val.radius) B.chart)
    (hproject : g.project = fun a => tileProject a.1) {ν : ℝ} (hν : ν ≤ 4)
    (fits : g.fits _ _ _ (fun _ => true) h ν) (q : (B.placedStep child L ω g).Index e) :
    let out := (B.placedStep child L ω g).result e q
    (∀ v, Catalog.relative d (out.site v) ∈ B.successorSites n e) ∧
    ∀ c, out.charged c = true → dist (out.site (out.pack.layout.src c)) (out.site (out.pack.layout.dst c)) ≤ 2*h := by
  intro out
  let input := fun i => (child i).pack
  let step := B.placedStep child L ω g
  let r := fun t : B.types => t.val.radius
  let pat := publicPattern r B.chart n
  choose lifts hlifts hmem using fun i => exists_catalog_site_lifts (d+2*n) S ((child i).site) (sitesMem i)
  have hl (i) (v : (child i).pack.layout.Site) :
      productProjection ((d+1)+2*n) (lifts i v) = childSites child i v := by
    change _ = levelCast (Nat.add_right_comm d (2*n) 1) ((child i).site v)
    rw [← hlifts i v,cast_projection]
  let pub := publicPlacementForBin r B.chart input (childSites child) ω step.bin S lifts hl hmem g hold hchart hproject
  have sites := Catalog.actual_sites e (parallelPacks input) step.bin step.perm step.positive d pat S g q
    pub.copyMotion pub.oldLift pub.oldDeck pub.oldType pub.moved pub.code pub.chartEq pub.deck pub.projects
  have short (c : (parallelPacks input).layout.Edge) (hc : (step.bin c).isSome = true) :
      dist (g.old ((parallelPacks input).layout.src c)) (g.old ((parallelPacks input).layout.dst c)) ≤ 2*h := by
    cases hb : step.bin c with
    | none => simp [hb] at hc
    | some a =>
      rw [g.bin_length c a hb]
      exact mul_le_mul_of_nonneg_left (fits.1 a).2 (by norm_num)
  exact result_bounds child step e q (pat.nextSites e S) (2*h) sites
    (preserved_wire_cap e (parallelPacks input) step.bin step.perm step.positive g hν fits short q)

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenCatalogProgram.lean
section

/-!
# From finitely prepared stage templates to the concrete physical program

The stage's relative sites, length cutoff, word length, quotient depth
threshold and concentration constants are fixed before its fan-in or input
packs. Its operation acts on the actual child networks. The canonical
histogram outputs are stored directly, including their tracked midpoints.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Cover Crossing Epoch CombiningStep PlacedStep
open scoped Classical

variable {D m k d : ℕ} {I P : Type} [Fintype I] {K : Type*} {bits : P → ℕ}

/-- The three geometric properties needed as inputs to the prepared
motion, signed-bin matching and concentration selection. -/
structure Catalog.PlacedAt (S : Finset (HyperbolicHost I)) (h : ℝ)
    (p : PlacedPack D P bits K I d) : Prop where
  /-- Every retained or inserted vertex is in a listed relative site class. -/
  sites : ∀ v, Catalog.relative d (p.site v) ∈ S
  /-- All charged cables satisfy the same fixed short scale. -/
  short : ∀ c, p.charged c = true → dist (p.site (p.pack.layout.src c)) (p.site (p.pack.layout.dst c)) ≤ 2*h
  /-- The tracked center of every active cable lies within half its endpoint distance of its source. -/
  midpoint : ∀ c, p.active c = true → dist (p.midpoint c) (p.site (p.pack.layout.src c)) ≤
    dist (p.site (p.pack.layout.src c)) (p.site (p.pack.layout.dst c)) / 2

variable [NeZero D] [Field K] {B : Type} [Fintype B] {child : Fin k → PlacedPack D P bits K I d} {out : ℕ}

/-- The successor catalog and unchanged short cap establish the full
preparation predicate on each actual output. Its tracked midpoint is
the quotient midpoint of these very endpoints. -/
theorem Catalog.PlacedAt.result (e : PaidIdentity K D m) (s : PlacedStep m B out child) (q : s.Index e)
    (next : Finset (HyperbolicHost I)) (h : ℝ)
    (hs : ∀ v, Catalog.relative out ((s.result e q).site v) ∈ next)
    (hl : ∀ c, (s.result e q).charged c = true →
      dist ((s.result e q).site ((s.result e q).pack.layout.src c))
        ((s.result e q).site ((s.result e q).pack.layout.dst c)) ≤ 2*h) :
    Catalog.PlacedAt next h (s.result e q) := by
  refine ⟨hs,hl,?_⟩
  intro c _
  let p := s.result e q
  exact (surfaceMidpoint_dist (p.site (p.pack.layout.src c)) (p.site (p.pack.layout.dst c))).1.le

namespace Adaptive

/-- A single uniform geometric preparation at a given finite catalog. Its
exact pack operation, both measured inputs and the next preparation are
available at every sufficiently deep quotient and every positive fan-in. -/
structure StageTemplate (e : PaidIdentity K D m) (I : Type) [Fintype I] (hCap hSaving ν : ℝ)
    (S : Finset (HyperbolicHost I)) where
  /-- Fixed relative addresses in one tile. -/
  Bin : Type
  /-- Enumeration of these addresses. -/
  [finite : Fintype Bin]
  /-- Relative-site catalog prepared for all possible joint output histograms. -/
  nextSites : Finset (HyperbolicHost I)
  /-- Chosen Hecke word length. -/
  word : ℕ
  /-- Lowest admissible output depth. -/
  floor : ℕ
  /-- Multiplier from minimum positive segment length. -/
  meanFactor : ℝ
  /-- Multiplier for the chosen independent whole-pack motions. -/
  motionFactor : ℝ
  /-- Both multipliers can be used in the stage calibration. -/
  nonneg : 0 ≤ meanFactor ∧ 0 ≤ motionFactor
  /-- Realize a geometric operation on these exact children, together with
  its measured motion data and closure on every attained histogram. -/
  run : ∀ (d : ℕ), floor ≤ d → ∀ {k : ℕ} (hk : 0 < k) {P : Type} {bits : P → ℕ}
    (child : Fin k → PlacedPack D P bits K I (d+2*word)),
    (∀ i, Catalog.PlacedAt S hCap (child i)) →
    ∃ s : PlacedStep m Bin d child, Nonempty (Measurements s hk hSaving ν meanFactor motionFactor) ∧
      ∀ q : s.Index e, Catalog.PlacedAt nextSites hCap (s.result e q)

attribute [instance] StageTemplate.finite

variable {hCap hSaving ν : ℝ} {e : PaidIdentity K D m} {S : Finset (HyperbolicHost I)}

/-- Use a stage on the actual scheduled input level by transporting along
the exact integer depth equation. -/
theorem StageTemplate.atLevel (t : StageTemplate e I hCap hSaving ν S) {old next : ℕ}
    (hlevel : old = next+2*t.word) (hfloor : t.floor ≤ next) (hk : 0 < k)
    (child : Fin k → PlacedPack D P bits K I old) (hchild : ∀ i, Catalog.PlacedAt S hCap (child i)) :
    ∃ s : PlacedStep m t.Bin next child, Nonempty (Measurements s hk hSaving ν t.meanFactor t.motionFactor) ∧
      ∀ q : s.Index e, Catalog.PlacedAt t.nextSites hCap (s.result e q) := by
  subst old
  exact t.run next hfloor hk child hchild

/-- The finite chain of chosen stage preparations. -/
abbrev StagePath (b : ℕ) (e : PaidIdentity K D m) (I : Type) [Fintype I] (hCap hSaving ν : ℝ) :=
  PreparedPath b (StageTemplate e I hCap hSaving ν) (fun _ t => t.nextSites)

variable {b : ℕ} (path : StagePath b e I hCap hSaving ν)

/-- Install one measured program directly on the stage states selected by
the prepared path. Every successor is the original physical result of
its chosen step. All thresholds hold simultaneously for this schedule. -/
theorem StagePath.exists_program (terminal last : ℕ) (hk : 0 < k)
    (hf : ∀ i : Fin b, (path.pattern i).floor ≤ Levels.level (fun j => (path.pattern j).word) terminal last (i.val+1)) :
    let levels := Levels.level (fun i => (path.pattern i).word) terminal last
    let good := fun n (p : PlacedPack D (Port k P n) (width bits k n) K I (levels n)) =>
      Catalog.PlacedAt (path.catalog n) hCap p
    ∃ F : Program (B := fun i => (path.pattern i).Bin) e (fun n (p : Program.Prepared good n) => p.val),
      (∀ i c, Nonempty (Measurements (F.step i c) hk hSaving ν (path.pattern i).meanFactor
        (path.pattern i).motionFactor)) ∧
      ∀ i c q, (F.advance i c q).val = (F.step i c).result e q := by
  intro levels good
  have H (i : Fin b) (c : Fin k → Program.Prepared good i.val) :=
    (path.pattern i).atLevel (Levels.step_depth (fun j => (path.pattern j).word) terminal last i)
      (hf i) hk (fun j => (c j).val) (fun j => (c j).property)
  choose step measure closed using H
  have ok (i : Fin b) (c : Fin k → Program.Prepared good i.val) (q : (step i c).Index e) :
      good (i.val+1) ((step i c).result e q) := by
    change Catalog.PlacedAt (path.catalog (i.val+1)) hCap _
    rw [path.next i]
    exact closed i c q
  exact ⟨Program.ofClosed e good step ok,measure,fun _ _ _ => rfl⟩

end Adaptive
end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenCatalogEpoch.lean
section

/-!
# One physical shortening epoch over a finite path of prepared catalogs

Once each finite relative catalog has a geometric stage preparation, no
step witness or physical program has to be supplied by the input packs.
The path, cumulative depth drop and stage coefficients are fixed before
the fan-in. The output bounds and exact public histories belong to a
single program installed on the actual leaves at the given deep level.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Cover Epoch Filter Topology PlacedStep
open scoped Classical

variable {I P : Type} [Fintype I] {D m k b : ℕ} [NeZero D] {K : Type*} [Field K]
    {bits : P → ℕ} {e : PaidIdentity K D m} {hCap hSaving ν : ℝ}

namespace StagePath

variable (path : StagePath b e I hCap hSaving ν)

/-- The actual cover depths of the entire prepared path starting at the
specified high level, including a last word reserved for the site motion. -/
def depths (last high : ℕ) : ℕ → ℕ :=
  let word := fun i => (path.pattern i).word
  Levels.level word (high - Levels.totalDrop word last) last

/-- A single high-level threshold checks every intermediate depth floor and
the chosen floor for the final site motion. -/
def threshold (last lastFloor : ℕ) : ℕ := Levels.totalDrop (fun i => (path.pattern i).word) last +
  (lastFloor + ∑ i, (path.pattern i).floor)

/-- Actual admissible public states on the chosen path of quotient levels. -/
abbrev State (P : Type) (bits : P → ℕ) (k last high j : ℕ) :=
  {p : PlacedPack D (Port k P j) (width bits k j) K I (path.depths last high j) //
    Catalog.PlacedAt (path.catalog j) hCap p}

/-- Every such deep input level admits one actual, measured, directly stored
program with all tile counts bounded by the original product tile count. -/
theorem program_at_start (last lastFloor high : ℕ) (hhigh : path.threshold last lastFloor ≤ high)
    (hk : 0 < k) :
    path.depths last high 0 = high ∧
    lastFloor ≤ high - Levels.totalDrop (fun i => (path.pattern i).word) last ∧
    (∀ j, Fintype.card (I → Deck (path.depths last high j+1)) ≤ Fintype.card (I → Deck (high+1))) ∧
    ∃ F : Program (B := fun i => (path.pattern i).Bin) e (fun n (p : path.State P bits k last high n) => p.val),
      (∀ i c, Nonempty (Measurements (F.step i c) hk hSaving ν (path.pattern i).meanFactor
        (path.pattern i).motionFactor)) ∧
      ∀ i c q, (F.advance i c q).val = (F.step i c).result e q := by
  let word := fun i => (path.pattern i).word
  let terminal := high - Levels.totalDrop word last
  obtain ⟨hstart,hlast,hfloor⟩ := Levels.of_start word last lastFloor (fun i => (path.pattern i).floor) hhigh
  refine ⟨hstart,hlast,fun j => ?_,path.exists_program terminal last hk hfloor⟩
  exact (Levels.tiles_le_start word I terminal last j).trans_eq (congrArg (fun n =>
    Fintype.card (I → Deck (n+1))) hstart)

end StagePath

/-- The quantitative epoch on arbitrary actual placed input leaves. Each
stage's input measurements and output catalog closure follow from a single
preparation selected for that relative catalog, before the integer fan-in
and absolute cover levels. No numerical step estimates are inputs. -/
theorem exists_catalog_epoch (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ hSaving : ℝ, 0 < hSaving ∧
    ∀ L A : ℝ, 0 ≤ L → 0 ≤ A → ∃ b : ℕ, 0 < b ∧
    ∀ (hCap : ℝ) (initial : Finset (HyperbolicHost I)),
    (∀ S, Nonempty (StageTemplate e I hCap hSaving ν S)) →
    ∃ path : StagePath b e I hCap hSaving ν, path.catalog 0 = initial ∧
    ∀ Cin Cout : ℝ, 0 ≤ Cin → 0 ≤ Cout →
    ∃ weight : ℝ, 0 < weight ∧ ∃ E : ℝ, 0 < E ∧ ∀ᶠ k : ℕ in atTop, ∃ _hk : 0 < k,
    ∀ {P : Type} {bits : P → ℕ} (last lastFloor high : ℕ), path.threshold last lastFloor ≤ high →
      ∃ F : Program (B := fun i => (path.pattern i).Bin) e (fun n (p : path.State P bits k last high n) => p.val),
        (∀ i c q, (F.advance i c q).val = (F.step i c).result e q) ∧
        ∀ (M : ℝ), 0 ≤ M → ∀ a : Leaves k (path.State P bits k last high 0) b,
          allLeaves (fun p => p.val.length ≤ M * L ∧ p.val.concentration ≤ M * (Cin/weight)) b a →
          ∀ q : (F.system.histories b le_rfl a).Index,
          let out := ((F.system.layer b).state ((F.system.histories b le_rfl a).term q)).val
          (A*out.length + weight*Cout*out.concentration) / (k : ℝ)^b ≤
            M/2 + E * Fintype.card (I → Deck (high+1)) := by
  obtain ⟨ν,hν,hSaving,hh,epoch⟩ := exists_physical_epoch (I := I) e hm
  refine ⟨ν,hν,hSaving,hh,?_⟩
  intro L A hL hA
  obtain ⟨b,hb,calibrate⟩ := epoch L A hL hA
  refine ⟨b,hb,?_⟩
  intro hCap initial prepare
  obtain ⟨path,hpath⟩ := exists_prepared_path (StageTemplate e I hCap hSaving ν)
    (fun _ t => t.nextSites) prepare b initial
  refine ⟨path,hpath,?_⟩
  intro Cin Cout hin hout
  obtain ⟨weight,hw,E,hE,event⟩ := calibrate (fun i => (path.pattern i).Bin)
    (fun i => (path.pattern i).meanFactor) (fun i => (path.pattern i).motionFactor) Cin Cout
    (fun i => (path.pattern i).nonneg.1) (fun i => (path.pattern i).nonneg.2) hin hout
  refine ⟨weight,hw,E,hE,?_⟩
  filter_upwards [event] with k h
  obtain ⟨hk,h⟩ := h
  refine ⟨hk,?_⟩
  intro P bits last lastFloor high hhigh
  obtain ⟨_,_,vol,F,measured,stored⟩ := StagePath.program_at_start (P := P) (bits := bits) path last lastFloor high hhigh hk
  refine ⟨F,stored,?_⟩
  intro M hM a ha q
  exact h (StagePath.depths path last high) (fun n (p : StagePath.State path P bits k last high n) => p.val)
    F M _ hM (Nat.cast_nonneg _) (fun i => by exact_mod_cast vol (i.val+1)) measured a ha q

end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenCatalogCertificates.lean
section

/-!
# Keeping additional certificates for the same selected physical operations

A sampled placement can prove both the motion measurements and a public
record update. The program below selects a single jointly certified
operation at every realized child tuple. Thus a capacity or public-row
estimate proved for those same placements remains available after all
adaptive histograms have been chosen.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Epoch PlacedStep
open scoped Classical

variable {D m k b : ℕ} [NeZero D] {I P : Type} [Fintype I] {K : Type*} [Field K]
    {bits : P → ℕ} {e : PaidIdentity K D m} {hCap hSaving ν : ℝ}

/-- Choose all finite templates together with their stronger stage
certificates before selecting a level or fan-in. The successor catalog
is the successor of the same certified template. -/
theorem exists_stage_path_with (b : ℕ) (initial : Finset (HyperbolicHost I))
    (certificate : ∀ S, StageTemplate e I hCap hSaving ν S → Prop)
    (prepare : ∀ S, ∃ t : StageTemplate e I hCap hSaving ν S, certificate S t) :
    ∃ path : StagePath b e I hCap hSaving ν, path.catalog 0 = initial ∧
      ∀ i, certificate (path.catalog i.val) (path.pattern i) := by
  let T := fun S => {t : StageTemplate e I hCap hSaving ν S // certificate S t}
  obtain ⟨p,hp⟩ := exists_prepared_path T (fun _ t => t.val.nextSites)
    (fun S => (prepare S).elim fun t ht => ⟨⟨t,ht⟩⟩) b initial
  exact ⟨⟨p.catalog,fun i => (p.pattern i).val,p.next⟩,hp,fun i => (p.pattern i).property⟩

namespace Program

variable {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}

/-- Choose and store one concrete step satisfying an arbitrary joint
certificate on the original child tuple. Every local coefficient table,
midpoint, and charged edge is the one from that chosen result. -/
theorem exists_with
    (good : ∀ n, PlacedPack D (Port k P n) (width bits k n) K I (depth n) → Prop)
    (certificate : ∀ (i : Fin b) (c : Fin k → Prepared good i.val),
      PlacedStep m (B i) (depth (i.val+1)) (fun j => (c j).val) → Prop)
    (select : ∀ (i : Fin b) (c : Fin k → Prepared good i.val),
      ∃ s : PlacedStep m (B i) (depth (i.val+1)) (fun j => (c j).val), certificate i c s ∧
        ∀ q : s.Index e, good (i.val+1) (s.result e q)) :
    ∃ F : Program (B := B) e (fun n (p : Prepared good n) => p.val),
      (∀ i c, certificate i c (F.step i c)) ∧
      ∀ i c q, (F.advance i c q).val = (F.step i c).result e q := by
  choose step cert closed using select
  exact ⟨ofClosed e good step closed,cert,fun _ _ _ => rfl⟩

end Program

namespace StagePath

variable (path : StagePath b e I hCap hSaving ν) (last high : ℕ)

set_option maxHeartbeats 800000 in
/-- Select one program carrying both the analytic measurements and any
additional public or resource certificate for the very same stage choices.
The additional selection premise is on a single physical operation per
child tuple, before the profile is chosen. -/
theorem exists_program_with (hk : 0 < k)
    (extra : ∀ (i : Fin b) (c : Fin k → path.State P bits k last high i.val),
      PlacedStep m (path.pattern i).Bin (path.depths last high (i.val+1)) (fun j => (c j).val) → Prop)
    (select : ∀ (i : Fin b) (c : Fin k → path.State P bits k last high i.val),
      ∃ s : PlacedStep m (path.pattern i).Bin (path.depths last high (i.val+1)) (fun j => (c j).val),
        Nonempty (Measurements s hk hSaving ν (path.pattern i).meanFactor (path.pattern i).motionFactor) ∧
        extra i c s ∧ ∀ q : s.Index e, Catalog.PlacedAt (path.catalog (i.val+1)) hCap (s.result e q)) :
    ∃ F : Program (B := fun i => (path.pattern i).Bin) e (fun n (p : path.State P bits k last high n) => p.val),
      (∀ i c, Nonempty (Measurements (F.step i c) hk hSaving ν (path.pattern i).meanFactor
        (path.pattern i).motionFactor)) ∧ (∀ i c, extra i c (F.step i c)) ∧
      ∀ i c q, (F.advance i c q).val = (F.step i c).result e q := by
  let good := fun n (p : PlacedPack D (Port k P n) (width bits k n) K I (path.depths last high n)) =>
    Catalog.PlacedAt (path.catalog n) hCap p
  let cert := fun (i : Fin b) (c : Fin k → Program.Prepared good i.val)
      (s : PlacedStep m (path.pattern i).Bin (path.depths last high (i.val+1)) (fun j => (c j).val)) =>
    Nonempty (Measurements s hk hSaving ν (path.pattern i).meanFactor (path.pattern i).motionFactor) ∧ extra i c s
  have pick (i : Fin b) (c : Fin k → Program.Prepared good i.val) :=
    (select i c).imp fun s hs => show cert i c s ∧ ∀ q : s.Index e, good (i.val+1) (s.result e q) from
      ⟨⟨hs.1,hs.2.1⟩,hs.2.2⟩
  obtain ⟨F,hF,hstore⟩ := Program.exists_with (B := fun i => (path.pattern i).Bin) good cert pick
  exact ⟨F,fun i c => (hF i c).1,fun i c => (hF i c).2,hstore⟩

end StagePath
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenRetainedLoad.lean
section

/-!
# Retained records of moved child packs

A common sampled permutation, word tuple and deck translation move all sites
of each child. Its public records, prior boxes and expanded payload reach
only boundedly many source tiles per destination tile. Disjoint union adds
the resulting child costs, including separate external port intervals.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Cover Cover.Frame Crossing Epoch Framed Hecke Packing Finset
open scoped Classical BorderVNP.Epoch.Cube

/-- Exact per-tile count of a disjoint parallel union, for any tile test on
its sites. Old boxes, both cable ends, and all external intervals are counted
in their own constituent. -/
theorem parallel_localRecords {D k : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {K : Type*}
    (input : Fin k → Pack D P bits K) (ex : Bool) (prior payload : ∀ i, (input i).layout.Site → ℕ)
    (test : ∀ i, (input i).layout.Site → Prop) :
    localRecords (parallelPacks input).layout ex (fun v => prior v.1 v.2) (fun v => payload v.1 v.2)
      (fun v => test v.1 v.2) = ∑ i, localRecords (input i).layout ex (prior i) (payload i) (test i) := by
  let box (v : Σ i, (input i).layout.Site) := if test v.1 v.2 then boxCost ex (prior v.1 v.2) (payload v.1 v.2) else 0
  let src (c : Σ i, (input i).layout.Edge) := if test c.1 ((input c.1).layout.src c.2) then
    recordCost ex ((input c.1).layout.width c.2) else 0
  let dst (c : Σ i, (input i).layout.Edge) := if test c.1 ((input c.1).layout.dst c.2) then
    recordCost ex ((input c.1).layout.width c.2) else 0
  let port (x : Fin k × P) := if test x.1 ((input x.1).layout.attach x.2) then recordCost ex (bits x.2) else 0
  change (∑ v, box v) + (∑ c, src c) + (∑ c, dst c) + (∑ x, port x) = _
  rw [Fintype.sum_sigma,Fintype.sum_sigma,Fintype.sum_sigma,Fintype.sum_prod_type]
  simp only [localRecords,testedWidth,sum_add_distrib]
  rfl

private theorem cast_local_cap {D l d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {K : Type*}
    {I : Type} [Fintype I] (p : PlacedPack D P bits K I d) (hl : d+1 = l) (hpos : 0 < l)
    (prior payload : p.pack.layout.Site → ℕ) (ex : Bool) (M : ℕ)
    (h : ∀ t, localRecords p.pack.layout ex prior payload (fun v => productTileName d (p.site v) = t) ≤ M) :
    ∀ t, localRecords p.pack.layout ex prior payload
      (fun v => (fun k => addressAt l hpos (levelCast hl (p.site v) k)) = t) ≤ M := by
  subst l; exact h

namespace PreparedBins

/-- Uniform per-tile cap after the selected motions of all children, before
splitting their cables. Both record modes use the very same physical motions,
with a linear factor in the number of children. -/
theorem moved_children_localRecords (D n : ℕ) :
    ∃ C : ℕ, ∀ d {k : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {K : Type*}
      (child : Fin k → PlacedPack D P bits K (Cube D) ((d+1)+2*n))
      (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+2) n)
      (prior payload : ∀ i, (child i).pack.layout.Site → ℕ) (ex : Bool) (M : ℕ),
      (∀ i t, localRecords (child i).pack.layout ex (prior i) (payload i)
        (fun v => productTileName ((d+1)+2*n) ((child i).site v) = t) ≤ M) →
      ∀ t, localRecords (parallelPacks fun i => (child i).pack).layout ex
        (fun v => prior v.1 v.2) (fun v => payload v.1 v.2)
        (fun v => productTileName (d+1) (movedOld (fun i => (child i).pack) ω
          (childSites (d := d+1) (n := n) child) v) = t) ≤ C*k*M := by
  obtain ⟨C,hC⟩ := final_round_record_bounds n (Cube D)
  refine ⟨C,?_⟩
  intro d k P _ bits K child ω prior payload ex M hc t
  let input := fun i => (child i).pack
  let x := childSites (d := d+1) (n := n) child
  let out (i : Fin k) (v : (input i).layout.Site) := productTileName (d+1) (sampleMove (ω i) (x i v)) = t
  have bound (i : Fin k) : localRecords (input i).layout ex (prior i) (payload i) (out i) ≤ C*M := by
    let s := ω i
    let g (j : Cube D) := gammaSL 1 (s.2.2 j).out * wordMatrix s.2.1 j
    let hg : ∀ j, Clears (g j) n := sample_clears s
    let y (v : (input i).layout.Site) : SurfaceHost (Cube D) (d+2+2*n) := WithLp.toLp 2 (fun j => x i v (s.1 j))
    have hold (u) : localRecords (input i).layout ex (prior i) (payload i)
        (fun v => (fun j => addressAt (d+2+2*n) (by omega) (y v j)) = u) ≤ M := by
      let a (v : (input i).layout.Site) (j : Cube D) := addressAt (d+2+2*n) (by omega) (x i v j)
      have test : (fun v => (fun j => a v (s.1 j)) = u) = fun v => a v = u ∘ s.1.symm := by
        funext v; apply propext
        constructor
        · intro he; funext j
          simpa [Function.comp_def] using congrFun he (s.1.symm j)
        · intro he; funext j
          simpa [Function.comp_def] using congrFun he (s.1 j)
      change localRecords _ _ _ _ (fun v => (fun j => a v (s.1 j)) = u) ≤ M
      rw [test]
      exact cast_local_cap (child i) (Nat.add_right_comm (d+1) (2*n) 1) (by omega) _ _ _ _ (hc i) _
    have H := hC d g hg (input i).layout y (prior i) (payload i) ex M hold t
    simp only [surfaceAddress_roundedSite] at H
    exact H
  calc
    _ = ∑ i, localRecords (input i).layout ex (prior i) (payload i) (out i) :=
      parallel_localRecords input ex prior payload out
    _ ≤ ∑ _i : Fin k, C*M := sum_le_sum fun i _ => bound i
    _ = _ := by simp [Nat.mul_left_comm,Nat.mul_assoc]

end PreparedBins

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochRoundInputGeometry.lean
section

/-!
# Finite relative catalogs of the exact starting subdivision

The relative site alphabet contains the origin and the catalog hop ends.
An oriented catalog segment and one common integral translation recover
both physical cable endpoints and their selected midpoint. At every
sufficiently deep level the cable has its exact positive catalog length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open BorderVNP.Shortening BorderVNP.Shortening.Catalog BorderVNP.Crossing BorderVNP.Epoch Finset
open scoped Classical

variable {I P : Type} [Fintype I] {D d : ℕ} {bits : P → ℕ} {R : Type*} [CommSemiring R]
  {L h : ℝ} {p : Pack D P bits R}

/-- Oriented segment type of one fixed catalog hop. -/
noncomputable def hopType (hh : 0 < h) (t : Hop I L h) : SegmentType I where
  center := (framedHop hh t).center
  direction := (framedHop hh t).direction
  unit := (framedHop hh t).unit
  radius := hopLength h t.1 / 2
  positive := half_pos (hopLength_bounds hh t.1).1

/-- The finite normalized site catalog, including all inserted equality sites. -/
noncomputable def startingSites (I : Type) [Fintype I] (L h : ℝ) : Finset (HyperbolicHost I) :=
  insert (normalize (productOrigin I)) (univ.image (fun t : Hop I L h => normalize (hopPosition t 1)))

/-- Site locations of the real starting network are in the fixed relative site alphabet. -/
theorem initial_site_catalog (s : SiteRoutes p I d L) (hh : 0 < h) (v : (s.initialPlacedPack hh).pack.layout.Site) :
    relative d ((s.initialPlacedPack hh).site v) ∈ startingSites I L h := by
  classical
  rcases v with v | ⟨e,j⟩
  · change relative d (productProjection _ (translatePoint _ (productOrigin I))) ∈ _
    rw [relative_projection,normalize_translate]
    exact mem_insert_self _ _
  · by_cases he : s.active e
    · change relative d (s.physical h (.inr ⟨e,j⟩)) ∈ _
      rw [s.physical_equality he,relative_projection,normalize_translate]
      exact mem_insert_of_mem (mem_image.mpr ⟨_,mem_univ _,rfl⟩)
    · have hj := j.isLt
      simp [routes,he] at hj

/-- One cutoff works for all depths, all inputs and all active subdivided cables. Each
entry identifies its two true endpoints and its true selected midpoint by a single
common tile translation, and realizes the exact catalog length. -/
theorem initial_framed_catalog (I : Type) [Fintype I] {L h : ℝ} (hh : 0 < h) :
    ∃ l, ∀ d, l ≤ d+1 → ∀ {D : ℕ} {P : Type} {bits : P → ℕ} {R : Type*} [CommSemiring R]
      {p : Pack D P bits R} (s : SiteRoutes p I d L),
      let initial := s.initialPlacedPack hh
      ∀ e : initial.pack.layout.Edge, initial.charged e = true →
      ∃ (t : Hop I L h) (a : I → gamma 1),
        productProjection (d+1) (translatePoint a (hopType hh t).ends.1) = initial.site (initial.pack.layout.src e) ∧
        productProjection (d+1) (translatePoint a (hopType hh t).ends.2) = initial.site (initial.pack.layout.dst e) ∧
        productProjection (d+1) (translatePoint a (hopType hh t).center) = initial.midpoint e ∧
        dist (initial.site (initial.pack.layout.src e)) (initial.site (initial.pack.layout.dst e)) =
          2*(hopType hh t).radius ∧ 2*(hopType hh t).radius ≤ h := by
  obtain ⟨l,hl⟩ := eventually_hop_length (I := I) (L := L) hh
  refine ⟨l,?_⟩
  intro d hd D P bits R _ p s initial e he
  rcases e with ⟨c,j⟩
  change s.active c = true at he
  let t : Hop I L h := (s.step c he,⟨j.val,s.hop_index he j⟩)
  let a := s.origin (p.layout.src c)
  have ha := s.physical_source he j
  have hb := s.physical_target he j
  have hleft : (hopType hh t).ends.1 = hopPosition t 0 := (framedHop hh t).first
  have hright : (hopType hh t).ends.2 = hopPosition t 1 := (framedHop hh t).last
  refine ⟨t,a,?_,?_,?_,?_,?_⟩
  · rw [hleft]; exact ha.symm
  · rw [hright]; exact hb.symm
  · change _ = if he' : s.active c then _ else _
    simp only [he,reduceDIte]
    rfl
  · change dist (s.physical h ((p.layout.subdivide (s.routes h)).src ⟨c,j⟩))
      (s.physical h ((p.layout.subdivide (s.routes h)).dst ⟨c,j⟩)) = 2*(hopType hh t).radius
    rw [ha,hb]
    exact (hl (d+1) hd a t).trans (by change _ = 2*(hopLength h t.1/2); ring)
  · change 2*(hopLength h t.1/2) ≤ h
    linarith [(hopLength_bounds hh t.1).2]

private theorem center_to_first (t : SegmentType I) : dist t.center t.ends.1 = t.radius := by
  have zero : productLine t.direction 0 = productChart 0 := by
    ext1 i
    change tangentLine (unitDirection (t.direction i)) (0 * ‖t.direction i‖) = tangentChart 0
    simp [tangentLine]
  have hc := (congrArg (shiftTo t.center) zero).trans (shiftTo_chart_zero _)
  calc
    _ = dist (shiftTo t.center (productLine t.direction 0))
        (shiftTo t.center (productLine t.direction (-t.radius))) := congrArg (fun x => dist x _) hc.symm
    _ = _ := by rw [(shiftTo_isometry _).dist_eq,dist_productLine,zero_sub,neg_neg,abs_of_pos t.positive,t.unit,mul_one]

/-- The physical input of the prepared epoch satisfies its full three-part catalog predicate
at every sufficiently deep level, uniformly in the starting site pack. -/
theorem initial_placedAt (I : Type) [Fintype I] {L h : ℝ} (hh : 0 < h) :
    ∃ floor, ∀ d, floor ≤ d+1 → ∀ {D : ℕ} {P : Type} {bits : P → ℕ} {R : Type*} [CommSemiring R]
      {p : Pack D P bits R} (s : SiteRoutes p I d L),
        PlacedAt (startingSites I L h) h (s.initialPlacedPack hh) := by
  obtain ⟨l,hl⟩ := initial_framed_catalog (L := L) I hh
  refine ⟨l,?_⟩
  intro d hd D P bits R _ p s
  refine ⟨s.initial_site_catalog hh,?_,?_⟩
  · intro e he
    obtain ⟨t,_,_,_,_,hdist,hlen⟩ := hl d hd s e he
    exact hdist.le.trans (hlen.trans (by linarith))
  · intro e he
    obtain ⟨t,a,hs,_,hm,hdist,_⟩ := hl d hd s e (((s.initialPlacedPack hh).active_iff _).mp he).1
    rw [hdist,← hm,← hs]
    apply (productProjection_dist_le _ _ _).trans
    rw [(translatePoint_isometry a).dist_eq,center_to_first]
    linarith

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochPlacedVariance.lean
section

/-!
# Variance controlled by the tracked concentration of each child pack

A catalog template can choose a different midpoint from the stored wire
record. Both lie within half the charged length of the same endpoint. This
allows the covering-fiber bound to use the stored midpoint concentration
on the input side, with a fixed enlargement of the neighborhood.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Cover Cover.Frame Crossing Epoch Framed Finset Hecke PackMotions
open scoped Classical BorderVNP.Epoch.Cube


variable {D copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
    {I : Type} [Fintype I]

/-- The tile norm over exactly the active edge subtype is the physical pack
concentration, for any Boolean implementation of its positive charge mask. -/
theorem PlacedPack.active_midpoint_concentration {d : ℕ} (p : PlacedPack D P bits K I d)
    (active : p.pack.layout.Edge → Bool)
    (ha : ∀ c, active c = true ↔ p.charged c = true ∧ p.site (p.pack.layout.src c) ≠ p.site (p.pack.layout.dst c)) :
    tileConcentration (tileMass (fun c : {c : p.pack.layout.Edge // active c = true} =>
      fun i => addressAt (d+1) (by omega) (p.midpoint c.val i)) (fun c => (p.pack.layout.width c.val : ℝ))) =
    p.concentration := by
  classical
  have he (t : I → Deck (d+1)) :
      (∑ c : {c : p.pack.layout.Edge // active c = true},
        if productTileName d (p.midpoint c.val) = t then (p.pack.layout.width c.val : ℝ) else 0) =
      (testedWidth p.pack.layout.width (p.occupies t) : ℝ) := by
    let f (c : p.pack.layout.Edge) := if p.occupies t c then (p.pack.layout.width c : ℝ) else 0
    change _ = ((∑ c, if p.occupies t c then p.pack.layout.width c else 0 : ℕ) : ℝ)
    push_cast
    change _ = ∑ c, f c
    rw [← Fintype.sum_subtype_add_sum_subtype (fun c => active c = true) f]
    have hz : (∑ c : {c : p.pack.layout.Edge // ¬ active c = true}, f c.val) = 0 := by
      apply sum_eq_zero
      intro c _
      exact ite_eq_right (fun h => c.property ((ha c.val).mpr ⟨h.1,h.2.1⟩))
    rw [hz,add_zero]
    apply sum_congr rfl
    intro c _
    have hc := (ha c.val).mp c.property
    simp [f,PlacedPack.occupies,hc.1,hc.2]
  unfold tileConcentration PlacedPack.concentration CombiningStep.tileNorm
  congr 2
  apply congrArg binEnergy
  funext t
  exact he t

namespace PreparedBins

variable {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ}
    (B : PreparedBins D S h η)

/-- The catalog midpoint is within the half-length of the first actual
endpoint after quotient projection, independently of any choice of geodesic. -/
theorem Labels.midpoint_src_le {d : ℕ} (input : Fin copies → Pack D P bits K)
    (active : ∀ i, (input i).layout.Edge → Bool) (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) d)
    (L : Labels B input active sites) (w : Active input active) :
    dist (labelMidpoint (d := d) B input active L.kind L.lift w)
      (sites w.1 ((input w.1).layout.src w.2.val)) ≤ (L.kind w).val.radius := by
  let s := (L.kind w).val
  have zero : productLine s.direction 0 = productChart 0 := by
    ext1 i
    change tangentLine (unitDirection (s.direction i)) (0 * ‖s.direction i‖) = tangentChart 0
    simp [tangentLine]
  have hc : shiftTo s.center (productLine s.direction 0) = s.center := (congrArg (shiftTo s.center) zero).trans (shiftTo_chart_zero _)
  have hd : dist s.center s.ends.1 = s.radius := by
    change dist s.center (shiftTo s.center (productLine s.direction (-s.radius))) = _
    calc
      _ = dist (shiftTo s.center (productLine s.direction 0)) (shiftTo s.center (productLine s.direction (-s.radius))) :=
        congrArg (fun z => dist z _) hc.symm
      _ = _ := by rw [(shiftTo_isometry _).dist_eq, dist_productLine, zero_sub,neg_neg,abs_of_pos s.positive,s.unit,mul_one]
  rw [←L.src w]
  exact (productProjection_dist_le _ _ _).trans_eq (((translatePoint_isometry _).dist_eq _ _).trans hd)

private theorem square_refined_bound {T A : Type*} [Fintype T] [Fintype A]
    (f : A → ℝ) (g : T → ℝ) (v : ℝ) (hr : binEnergy f ≤ binEnergy g) (hg : tileConcentration g ≤ v) :
    (Fintype.card T : ℝ) * binEnergy f ≤ v^2 := by
  have h : Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy f) ≤ v :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr) (Real.sqrt_nonneg _)).trans hg
  have hf : 0 ≤ binEnergy f := sum_nonneg fun _ _ => sq_nonneg _
  have hs := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) h 2
  rwa [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt hf] at hs

set_option maxHeartbeats 1200000 in
/-- The exact single-pack radius bound in the motion selection uses the
concentration of any actual stored midpoints of the child. Its constant
precedes the cover level, the pack family, the labels and all samples. -/
theorem tracked_sample_energy (n : ℕ) :
    ∃ N : ℕ, ∀ d {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
      (input : Fin copies → Pack D P bits K) (active : ∀ i, (input i).layout.Edge → Bool)
      (sites : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (d+2+2*n))
      (L : Labels B input active sites)
      (tracked : Active input active → SurfaceHost (Cube D) (d+2+2*n)),
      (∀ w : Active input active, dist (tracked w) (sites w.1 ((input w.1).layout.src w.2.val)) ≤
        dist (sites w.1 ((input w.1).layout.src w.2.val)) (sites w.1 ((input w.1).layout.dst w.2.val))/2) →
      ∀ i (s : PackSample (lattice 1) elliptic (Cube D) (d+2) n),
      (Fintype.card (Cube D → Deck (d+2)) : ℝ) *
        binEnergy (fun a => (SeedIntervals.count (input i).layout (B.tag (d := d+2) (n := n) input active L.kind L.lift i s) a : ℝ)) ≤
      ((N:ℝ) * tileConcentration (tileMass (fun x : {x : (input i).layout.Edge // active i x = true} =>
        fun k => addressAt (d+2+2*n) (by omega) (tracked ⟨i,x⟩ k)) (fun x => ((input i).layout.width x.val : ℝ))))^2 := by
  classical
  obtain ⟨N,hN⟩ := sampleMove_nearby_tile_concentration (I := Cube D) (2*h) n
  refine ⟨N,?_⟩
  intro d copies P bits K input active sites L tracked ht i s
  let E := {x : (input i).layout.Edge // active i x = true}
  let mid (x : E) := labelMidpoint (d := d+2+2*n) B input active L.kind L.lift ⟨i,x⟩
  let weight (x : E) := ((input i).layout.width x.val : ℝ)
  let measure (x : E) := tracked ⟨i,x⟩
  have hd (x : E) : dist (measure x) (mid x) ≤ 2*h := by
    let w : Active input active := ⟨i,x⟩
    have hm := L.midpoint_src_le B input active sites w
    have hs := ht w
    rw [L.length w] at hs
    have hl := B.short (L.kind w).val (L.kind w).property
    have tr := dist_triangle (tracked w) (sites i ((input i).layout.src x.val)) (mid x)
    rw [dist_comm (sites i ((input i).layout.src x.val)) (mid x)] at tr
    linarith only [hm,hs,hl,tr]
  have HL := hN d s measure mid weight (fun _ => Nat.cast_nonneg _) hd
  have HR := tag_refines_midpoints (d := d) (n := n) B input active L.kind L.lift i s
  let tag := B.tag (d := d+2) (n := n) input active L.kind L.lift i s
  let mass := tileMass (fun x : E => productTileName (d+1) (sampleMove s (mid x))) weight
  exact square_refined_bound (fun a => (SeedIntervals.count (input i).layout tag a : ℝ)) mass _ HR HL

end PreparedBins

end Shortening

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochChoosePlaced.lean
section

/-! # One joint motion choice for the actual child packs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PreparedBins

open Cover Cover.Frame Crossing Epoch Framed Hecke PackMotions Packing
open scoped Classical BorderVNP.Epoch.Cube


variable {D : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

/-- Transporting a chosen source midpoint to an equal level leaves the
measured tile concentration equal to that of the original placed pack. -/
theorem cast_active_midpoint_concentration {d l : ℕ} (hl : d+1 = l) (hlpos : 0 < l)
    {P : Type} {bits : P → ℕ} {K : Type*} (p : PlacedPack D P bits K (Cube D) d) :
    tileConcentration (tileMass (fun c : {c : p.pack.layout.Edge // p.active c = true} =>
      fun k => addressAt l hlpos (levelCast hl (p.midpoint c.val) k)) (fun c => (p.pack.layout.width c.val : ℝ))) =
      p.concentration := by
  subst l
  exact p.active_midpoint_concentration p.active p.active_iff

/-- The variance radius used to choose independent whole-pack motions is a
uniform constant times the actual stored midpoint norm of each child. -/
theorem child_sample_energy (n : ℕ) :
    ∃ N : ℕ, ∀ d {copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
      (child : Fin copies → PlacedPack D P bits K (Cube D) ((d+1)+2*n))
      (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites (d := d+1) (n := n) child)),
      (∀ i (c : (child i).pack.layout.Edge), (child i).active c = true →
        dist ((child i).midpoint c) ((child i).site ((child i).pack.layout.src c)) ≤
          dist ((child i).site ((child i).pack.layout.src c)) ((child i).site ((child i).pack.layout.dst c))/2) →
      ∀ i (s : PackSample (lattice 1) elliptic (Cube D) (d+2) n),
      (Fintype.card (Cube D → Deck (d+2)) : ℝ) * binEnergy (fun a =>
        (SeedIntervals.count (child i).pack.layout
          (B.tag (d := d+2) (n := n) (fun j => (child j).pack) (fun j => (child j).active) L.kind L.lift i s) a : ℝ)) ≤
        ((N:ℝ)*(child i).concentration)^2 := by
  obtain ⟨N,H⟩ := B.tracked_sample_energy n
  refine ⟨N,?_⟩
  intro d copies P bits K child L hm i s
  let input := fun i => (child i).pack
  let act := fun i => (child i).active
  let eq := Nat.add_right_comm (d+1) (2*n) 1
  let tracked (w : Active input act) := levelCast eq ((child w.1).midpoint w.2.val)
  have ht (w : Active input act) : dist (tracked w) (childSites (d := d+1) (n := n) child w.1
      ((input w.1).layout.src w.2.val)) ≤
      dist (childSites (d := d+1) (n := n) child w.1 ((input w.1).layout.src w.2.val))
      (childSites (d := d+1) (n := n) child w.1 ((input w.1).layout.dst w.2.val))/2 := by
    simpa only [tracked,childSites,levelCast_dist] using hm w.1 w.2.val w.2.property
  have HB := H d input act (childSites (d := d+1) (n := n) child) L tracked ht i s
  exact HB.trans_eq (congrArg (fun z : ℝ => ((N:ℝ)*z)^2)
    (cast_active_midpoint_concentration eq (by omega) (child i)))

/-- There is one physical sample for each entire child that satisfies the
scaled bin deviation of (6.2). The old child midpoint norms alone determine
the error, after fixing the word depth and the prepared catalog. -/
theorem choose_child_samples (n : ℕ) :
    ∃ N : ℕ, ∀ d {copies : ℕ} [NeZero copies] {P : Type} {bits : P → ℕ} {K : Type*}
      (child : Fin copies → PlacedPack D P bits K (Cube D) ((d+1)+2*n))
      (L : Labels B (fun i => (child i).pack) (fun i => (child i).active) (childSites (d := d+1) (n := n) child)),
      (∀ i (c : (child i).pack.layout.Edge), (child i).active c = true →
        dist ((child i).midpoint c) ((child i).site ((child i).pack.layout.src c)) ≤
          dist ((child i).site ((child i).pack.layout.src c)) ((child i).site ((child i).pack.layout.dst c))/2) →
      ∀ X ≥ (0:ℝ), (∀ i, (child i).concentration ≤ X) →
      let input := fun i => (child i).pack
      let moved := B.tag (d := d+2) (n := n) input (fun i => (child i).active) L.kind L.lift
      ∃ ω : Fin copies → PackSample (lattice 1) elliptic (Cube D) (d+2) n,
        Real.sqrt (Fintype.card (Cube D → Deck (d+2))) *
          Real.sqrt (binEnergy (fun a => SeedIntervals.count (parallelPacks input).layout (jointBin input moved ω) a / copies -
            binMean input moved (sampleProb (d+2) n) a)) ≤ ((N:ℝ)*X)/Real.sqrt copies := by
  obtain ⟨N,H⟩ := B.child_sample_energy n
  refine ⟨N,?_⟩
  intro d copies _ P bits K child L hm X hX hc input moved
  apply choose_motions input moved (sampleProb (d+2) n)
    (fun i s => ((sampleProb_probability (d+2) n i).1 s).le) (fun i => (sampleProb_probability _ _ i).2)
    (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hX)
  intro i s
  exact (H d child L hm i s).trans (pow_le_pow_left₀
    (mul_nonneg (Nat.cast_nonneg N) (child i).nonneg.2) (mul_le_mul_of_nonneg_left (hc i) (Nat.cast_nonneg N)) 2)

end Shortening.PreparedBins

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochRoundPlacedFinish.lean
section

/-!
# Rounding the last physical node of a shortening epoch

The charge mask in the rounding estimate contains precisely the positive
charged segments, including all and only the midpoint records used by the
physical node. Every sewn output has the canonical quotient midpoints needed
by this identification.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PlacedPack

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round CombiningStep Finset
open scoped Classical

variable {D d : ℕ} {I : Type} [Fintype I] {P : Type} {R : Type*} {bits : P → ℕ} (p : PlacedPack D P bits R I d)

/-- Geometrically coincident edges have zero weighted length. -/
theorem positive_length : chargedLength p.pack.layout p.site p.active = p.length := by
  unfold chargedLength length
  apply sum_congr rfl
  intro e _
  by_cases h : p.site (p.pack.layout.src e) = p.site (p.pack.layout.dst e)
  · simp [active,h]
  · simp [active,h]

/-- The output midpoints are the quotient midpoints used by the rounding estimate. -/
def canonical : Prop := ∀ e, p.midpoint e = surfaceMidpoint
  (p.site (p.pack.layout.src e)) (p.site (p.pack.layout.dst e))

/-- The output charge mask and exact quotient midpoints identify the recurrence's X with the
tile concentration on which the final rounding estimate acts. -/
theorem final_coordinates {l : ℕ} (η : d+1 = l) (hc : p.canonical) :
    chargedLength p.pack.layout (levelCast η ∘ p.site) p.active = p.length ∧
    tileConcentration (midpointMass (by omega) (levelCast η ∘ p.site) p.active) = p.concentration := by
  subst l
  refine ⟨p.positive_length,?_⟩
  have h := p.active_midpoint_concentration p.active p.active_iff
  have hm (e : Wires p.pack p.active) : p.midpoint e.val =
      surfaceMidpoint (p.site (p.pack.layout.src e.val)) (p.site (p.pack.layout.dst e.val)) := hc e.val
  simp_rw [hm] at h
  convert! h using 1

end Shortening.PlacedPack

namespace Shortening.PlacedStep

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch
variable {D m k d d' : ℕ} {I : Type} [Fintype I] [NeZero D] {P B : Type} [Fintype B] {bits : P → ℕ} {K : Type*} [Field K]
    {child : Fin k → PlacedPack D P bits K I d} (s : PlacedStep m B d' child)
    (e : PaidIdentity K D m)

/-- The final physical node satisfies the midpoint convention on every attained histogram. -/
theorem result_canonical (i : s.Index e) : (s.result e i).canonical := fun _ => rfl

end Shortening.PlacedStep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochRoundCatalog.lean
section

/-!
# A fixed terminal segment catalog determines a uniform return to sites

Preparation of the physical last step supplies finite lifted endpoint pairs
before the input fan-in or the cover depth is specified. Restricting this set
to its permitted lengths gives the finite length list for the site motion.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open BorderVNP.Shortening BorderVNP.Shortening.Catalog BorderVNP.Cover BorderVNP.Cover.Frame
open BorderVNP.Crossing Finset
open scoped Classical

/-- Every positive charged segment has its actual length in the fixed terminal catalog. -/
def FitsCatalog {I : Type} [Fintype I] {D l : ℕ} {P : Type} {R : Type*} {bits : P → ℕ}
    (p : PlacedPack D P bits R I l) (V : Set (SegmentType I)) (h : ℝ) : Prop :=
  ∀ e : Wires p.pack p.active,
    dist (p.site (p.pack.layout.src e.val)) (p.site (p.pack.layout.dst e.val)) ≤ h ∧
    ∃ v ∈ V, Realizes (p.site (p.pack.layout.src e.val)) (p.site (p.pack.layout.dst e.val)) v.ends

/-- The result of moving one physical terminal pack and returning its vertices to sites.
The site data refer to the identical underlying algebraic pack. -/
structure SiteOutput {I : Type} [Fintype I] {D l : ℕ} {P : Type} [Fintype P] {R : Type*} {bits : P → ℕ}
    (p : PlacedPack D P bits R I l) (d : ℕ) (L A Cout : ℝ) (H : ℕ) where
  /-- Integral addresses and allowed nonlocal moves in the final site pack. -/
  routes : SiteRoutes p.pack I d L
  /-- Actual remaining site width. -/
  width_le : routes.nonlocalWidth ≤ A*p.length
  /-- Actual site incidence concentration. -/
  concentration_le : routes.incidenceConcentration ≤ Cout*p.concentration
  /-- Both modes of the record count under this very same realization. -/
  records_le : ∀ (ex : Bool) (prior payload : p.pack.layout.Site → ℕ) (M : ℕ),
    (∀ t, localRecords p.pack.layout ex prior payload (fun v => productAddress l (p.site v) = t) ≤ M) →
    ∀ t, localRecords p.pack.layout ex prior payload (fun v => reduceMove d (routes.origin v) = t) ≤ H*M

/-- The bounded terminal segment population furnished by the last step gives uniform
site bounds with the length coefficient and site budget fixed before the catalog. -/
theorem terminal_catalog_rounding : ∃ C ≥ (0:ℝ), ∀ (I : Type) [Fintype I] (h : ℝ), 4*h ≤ 1 →
    ∃ L > (0:ℝ), (∀ s : I → gamma 1, s ≠ 1 → (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) →
      s ∈ allowedMoves I L) ∧
    ∀ (V : Set (SegmentType I)), V.Finite → ∃ (a H : ℕ) (Cout : ℝ), 0 ≤ Cout ∧
      ∀ {d l D : ℕ} (_η : l+1 = d+2+2*a) {P : Type} [Fintype P] {R : Type*} {bits : P → ℕ}
        (p : PlacedPack D P bits R I l), p.canonical → FitsCatalog p V h →
        Nonempty (SiteOutput p (d+1) L (Fintype.card I*C) Cout H) := by
  classical
  obtain ⟨C,hC,round⟩ := final_site_rounding
  refine ⟨C,hC,?_⟩
  intro I _ h h4
  obtain ⟨L,hL,hgen,prep⟩ := round I h
  refine ⟨L,hL,hgen,?_⟩
  intro V hV
  let S := {v : SegmentType I | v ∈ V ∧ dist v.ends.1 v.ends.2 ≤ h}
  have hS : S.Finite := hV.subset (fun _ hv => hv.1)
  let := hS.fintype
  let r (s : S) := dist s.val.ends.1 s.val.ends.2
  obtain ⟨a,m,N,H,u,hu,run⟩ := prep r (fun _ => dist_nonneg) (fun s => by linarith [s.property.2])
    (fun s => s.property.2)
  refine ⟨a,H,2*N,by positivity,?_⟩
  intro d l D η P _ R bits p hcanon hfit
  have htag (e : Wires p.pack p.active) : ∃ j : S,
      dist (levelCast η (p.site (p.pack.layout.src e.val))) (levelCast η (p.site (p.pack.layout.dst e.val))) = r j := by
    obtain ⟨hcap,v,hv,_,_,_,he⟩ := hfit e
    exact ⟨⟨v,hv,he.le.trans hcap⟩,(levelCast_dist η _ _).trans he.symm⟩
  choose tag ht using htag
  obtain ⟨_,s,_,_,hw,hx,hr⟩ := run d p.pack (levelCast η ∘ p.site) p.active tag ht
  obtain ⟨hW,hX⟩ := p.final_coordinates η hcanon
  rw [hW] at hw
  rw [hX] at hx
  refine ⟨⟨s,hw,hx,?_⟩⟩
  intro ex prior payload M hold t
  apply hr ex prior payload M _ t
  have htrans {n : ℕ} (eqn : l+1 = n) : ∀ s,
      localRecords p.pack.layout ex prior payload (fun v =>
        (fun k => addressAt n (by omega) (levelCast eqn (p.site v) k)) = s) ≤ M := by
    subst n; exact hold
  exact htrans η

end Epoch.Round

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochRoundHistory.lean
section

/-!
# The actual physical output at a public histogram

The history stores its computed state, which can reindex a pack. The final
motion acts directly on the network produced by the last combining step.
Its tensor and its measured costs agree with the stored state, and its
midpoints satisfy the canonical convention by construction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open BorderVNP.Packing BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch.Round Finset
open scoped Classical

/-- The maximum over the individual input sites of a flat K^b leaf array. -/
noncomputable def maximumLeaf {k b : ℕ} (hk : 0 < k) {A : Type*} (flat : Fin (k^b) → A)
    (cost : A → ℝ) := univ.sup' ⟨⟨0,pow_pos hk _⟩,mem_univ _⟩ (fun i => cost (flat i))

/-- Every physical input leaf is bounded by the maximum over this very tuple. -/
theorem leaf_le_maximum {k b : ℕ} (hk : 0 < k) {A : Type*} (flat : Fin (k^b) → A) (cost : A → ℝ)
    (i : Fin (k^b)) : cost (flat i) ≤ maximumLeaf hk flat cost := le_sup' (fun j => cost (flat j)) (mem_univ i)

/-- A pointwise bound on the original leaf array holds at every nested leaf of the program. -/
theorem allLeaves_of_flat {k : ℕ} {A : Type*} (test : A → Prop) (b : ℕ) (flat : Fin (k^b) → A)
    (hf : ∀ i, test (flat i)) : allLeaves test b (leavesEquiv k A b flat) := by
  induction b with
  | zero => exact hf 0
  | succ n ih => exact fun i => ih (fun j => flat (copyIndex k n (i,j))) (fun j => hf _)

namespace Program

variable {I : Type} [Fintype I] {k b D m : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (F : Program (B := B) e view)

/-- Use the installed physical layout and local tables at the final physical node. -/
noncomputable def executed : (n : ℕ) → (F.system.layer n).Name →
    PlacedPack D (Port k P n) (width bits k n) K I (depth n)
  | 0, z => view 0 z
  | j+1, z => (F.step ⟨j,z.2.1.down⟩ (fun i => (F.system.layer j).state (z.1 i))).result e z.2.2

set_option maxHeartbeats 2000000 in
/-- All measured state coordinates and the tensor survive any reindexing at storage. -/
theorem executed_coordinates (n : ℕ) (z : (F.system.layer n).Name) :
    (F.executed n z).pack.tensor = (view n ((F.system.layer n).state z)).pack.tensor ∧
    (F.executed n z).length = (view n ((F.system.layer n).state z)).length ∧
    (F.executed n z).concentration = (view n ((F.system.layer n).state z)).concentration := by
  cases n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ j =>
    let i : Fin b := ⟨j,z.2.1.down⟩
    let c := fun a => (F.system.layer j).state (z.1 a)
    let x : (F.step i c).Index e := z.2.2
    exact ⟨funext (fun t => (F.tensor i c x t).symm),(F.length i c x).symm,(F.concentration i c x).symm⟩

/-- The actual output at every positive stage has the terminal midpoint convention. -/
theorem executed_canonical {n : ℕ} (hn : 0 < n) (z : (F.system.layer n).Name) : (F.executed n z).canonical := by
  cases n with
  | zero => omega
  | succ j => exact PlacedStep.result_canonical _ e _

/-- Attained terminal profiles for the original flat input tuple. -/
abbrev Hist (flat : Fin (k^b) → A 0) := (F.system.histories b le_rfl (leavesEquiv k (A 0) b flat)).Index

/-- Actual final placed network of an attained terminal profile. -/
noncomputable def terminal (flat : Fin (k^b) → A 0) (x : F.Hist flat) :=
  F.executed b ((F.system.histories b le_rfl (leavesEquiv k (A 0) b flat)).term x)

/-- Exact tensor expansion at the true final physical pack, with the original flat port ordering. -/
theorem terminal_tensor (flat : Fin (k^b) → A 0) (ports : Ports (fun z : Fin (k^b) × P => bits z.2)) :
    (parallelPacks (fun i => (view 0 (flat i)).pack)).tensor ports =
      ∑ x : F.Hist flat, (flattenPack b (F.terminal flat x).pack).tensor ports := by
  apply (F.system.tensor_flatHistories _ F.exact b le_rfl flat ports).trans
  apply sum_congr rfl
  intro x _
  rw [tensor_flattenPack,tensor_flattenPack]
  exact congrFun (F.executed_coordinates b ((F.system.histories b le_rfl (leavesEquiv k (A 0) b flat)).term x)).1.symm (nestedPorts bits k b ports)

end Program
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochRoundClosure.lean
section

/-!
# Closing the one-epoch site estimate on actual physical histories

A fixed site budget and length-to-site coefficient are chosen before the
round count. A finite terminal template set, and the preparation constants
of those rounds, determine the common final motion list, site weight and
fan-in threshold. The resulting site potential is bounded on each attained
profile by half the largest of the original flat leaf potentials, plus the
tile-count term in (6.1). The exact tensor identity is on these same physical
layouts, with the original flat port ordering.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Round

open BorderVNP.Shortening BorderVNP.Shortening.Adaptive BorderVNP.Shortening.PlacedStep
open BorderVNP.Packing BorderVNP.Shortening.Catalog BorderVNP.Crossing BorderVNP.Cover Filter Topology Finset
open scoped Classical

universe u

/-- Finiteness of the actual recursively nested port list. -/
@[instance_reducible] noncomputable def portFintype {k b : ℕ} {P : Type} [Fintype P] : Fintype (Port k P b) :=
  Fintype.ofEquiv (Fin (k^b) × P) (portEquiv k P b).symm

attribute [local instance] portFintype

/-- A physical starting state generated by exact subdivision of an input site pack. -/
structure InitialSites {I : Type} [Fintype I] {D d : ℕ} {P : Type} {bits : P → ℕ} {R : Type*} [CommSemiring R]
    (p : PlacedPack D P bits R I d) (L : ℝ) {δ : ℝ} (hδ : 0 < δ) where
  /-- Original input algebraic pack. -/
  pack : Pack D P bits R
  /-- Site names and allowed moves of every active cable. -/
  routes : SiteRoutes pack I d L
  /-- The stored initial state is exactly its tensor-preserving subdivision. -/
  realizes : p = routes.initialPlacedPack hδ

/-- The flat tensor of all actual routed inputs agrees with the flat tensor of
their initial geodesic equality subdivisions. -/
theorem input_tensor {I : Type} [Fintype I] {D k b l : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} [CommSemiring K]
    {L δ : ℝ} {hδ : 0 < δ} (state : Fin (k^b) → PlacedPack D P bits K I l)
    (sites : ∀ a, InitialSites (state a) L hδ)
    (x : Ports (fun z : Fin (k^b) × P => bits z.2)) :
    (parallelPacks (fun i => (sites i).pack)).tensor x =
      (parallelPacks (fun i => (state i).pack)).tensor x := by
  calc
    _ = ∏ i, (sites i).pack.tensor (fun p => x (i,p)) := Network.parallel_value _ _ x
    _ = ∏ i, (state i).pack.tensor (fun p => x (i,p)) := by
      apply prod_congr rfl
      intro i _
      have hs := congrArg (fun z : PlacedPack D P bits K I l => z.pack.tensor) (sites i).realizes
      exact congrFun (((sites i).routes.tensor_subdivided δ).symm.trans hs.symm) _
    _ = _ := (Network.parallel_value _ _ x).symm

/-- The site conclusion of (6.1) on all concrete histograms. The remaining inputs are the
physical measurement witnesses of each prepared combining step and the finite terminal
segment catalog established on those very steps. -/
theorem actual_site_epoch {I : Type} [Fintype I] {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    (hm : 0 < m) :
    ∃ L > (0:ℝ), (∀ s : I → gamma 1, s ≠ 1 → (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) →
      s ∈ allowedMoves I L) ∧
    ∃ ν > (0:ℝ), ∃ h > (0:ℝ), ∃ b : ℕ, 0 < b ∧
    ∀ {δ : ℝ} (hδ : 0 < δ) (templates : Set (SegmentType I)), templates.Finite →
    ∃ (a H : ℕ) (A Cout : ℝ),
    ∀ (B : Fin b → Type) [∀ i, Fintype (B i)] (u v : Fin b → ℝ), (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) →
    ∃ weight > (0:ℝ), ∃ E > (0:ℝ), ∀ᶠ k : ℕ in atTop, ∃ hk : 0 < k,
    ∀ {P : Type} [Fintype P] {bits : P → ℕ} {states : ℕ → Type u} (depth : ℕ → ℕ)
      (view : ∀ j, states j → PlacedPack D (Port k P j) (width bits k j) K I (depth j))
      (F : Program (B := B) e view)
      (V : ℝ), 0 ≤ V → (∀ i : Fin b, (Fintype.card (I → Deck (depth (i.val+1)+1)) : ℝ) ≤ V) →
      (∀ i c, Nonempty (Measurements (F.step i c) hk h ν (u i) (v i))) →
      ∀ (d : ℕ), depth b+1 = d+2+2*a → ∀ (flat : Fin (k^b) → states 0) (sites : ∀ i, InitialSites (view 0 (flat i)) L hδ),
      (∀ i : F.Hist flat, FitsCatalog (F.terminal flat i) templates (1/4)) →
      ∃ output : ∀ i : F.Hist flat, SiteOutput (F.terminal flat i) (d+1) L A Cout H,
        (∀ i, (output i).routes.potential weight / (k : ℝ)^b ≤
          maximumLeaf hk id (fun z => (sites z).routes.potential weight) / 2 + E*V) ∧
        ∀ x : Ports (fun z : Fin (k^b) × P => bits z.2),
          (parallelPacks (fun i => (sites i).pack)).tensor x =
            ∑ i : F.Hist flat, (flattenPack b (F.terminal flat i).pack).tensor x := by
  classical
  obtain ⟨C,hC,prepare⟩ := terminal_catalog_rounding
  obtain ⟨L,hL,hgen,final⟩ := prepare I (1/4) (by norm_num)
  obtain ⟨ν,hν,h,hh,scale⟩ := exists_physical_epoch (I := I) e hm
  obtain ⟨b,hb,epoch⟩ := scale L (Fintype.card I*C) hL.le (mul_nonneg (Nat.cast_nonneg (Fintype.card I)) hC)
  refine ⟨L,hL,hgen,ν,hν,h,hh,b,hb,?_⟩
  intro δ hδ templates hT
  obtain ⟨a,H,Cout,hout,finish⟩ := final templates hT
  refine ⟨a,H,Fintype.card I*C,Cout,?_⟩
  intro B _ u v hu hv
  obtain ⟨weight,hw,E,hE,event⟩ := epoch B u v (Fintype.card (Hop I L δ)) Cout hu hv (Nat.cast_nonneg _) hout
  refine ⟨weight,hw,E,hE,?_⟩
  filter_upwards [event] with k ek
  obtain ⟨hk,bound⟩ := ek
  refine ⟨hk,?_⟩
  intro P _ bits states depth view F V hV htiles hrows d hd flat sites fits
  let M := maximumLeaf hk id (fun z => (sites z).routes.potential weight)
  have hM : 0 ≤ M := by
    let i : Fin (k^b) := ⟨0,pow_pos hk _⟩
    obtain ⟨hn,hx⟩ := (sites i).routes.nonneg_width_concentration
    exact (add_nonneg hn (mul_nonneg hw.le hx)).trans (leaf_le_maximum hk id (fun z => (sites z).routes.potential weight) i)
  have start (i : Fin (k^b)) : (view 0 (flat i)).length ≤ M*L ∧ (view 0 (flat i)).concentration ≤
      M*(Fintype.card (Hop I L δ)/weight) := by
    rw [(sites i).realizes]
    exact ((sites i).routes.initial_placed_bounds hδ hL.le hw (leaf_le_maximum hk id (fun z => (sites z).routes.potential weight) i)).2
  let leaf := leavesEquiv k (states 0) b flat
  have est := bound depth view F M V hM hV htiles hrows leaf (allLeaves_of_flat _ b flat start)
  let output (i : F.Hist flat) : SiteOutput (F.terminal flat i) (d+1) L (Fintype.card I*C) Cout H := (finish hd (F.terminal flat i)
    (F.executed_canonical hb _) (fits i)).some
  refine ⟨output,?_,fun x => (input_tensor (fun j => view 0 (flat j)) sites x).trans (F.terminal_tensor flat x)⟩
  intro i
  obtain ⟨_,hW,hX⟩ := F.executed_coordinates b ((F.system.histories b le_rfl leaf).term i)
  apply le_trans _ (est i)
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold SiteRoutes.potential
  exact (add_le_add (output i).width_le (mul_le_mul_of_nonneg_left (output i).concentration_le hw.le)).trans_eq
    (by
      change Fintype.card I*C*(F.executed b _).length + weight*(Cout*(F.executed b _).concentration) = _
      rw [hW,hX]; ring)

end Epoch.Round

end BorderVNP
end Computability
end OAI

end
