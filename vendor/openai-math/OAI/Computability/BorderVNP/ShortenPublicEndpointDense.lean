-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.ShortenPublicEndpoint
import OAI.Computability.BorderVNP.PackedSiteEpochs
import OAI.Computability.BorderVNP.DiagonalTaggedHistoryCatalog
import OAI.Computability.BorderVNP.CellPrivateProcedure
import OAI.Computability.BorderVNP.ShortenDenseFitted
import OAI.Computability.BorderVNP.DiagonalExternalTileLookup
import OAI.Computability.BorderVNP.PackedHistoryNormalizedProjection
import OAI.Computability.BorderVNP.ParseBatchVerifierTrees
import OAI.Computability.BorderVNP.BranchIncidenceCount
import OAI.Computability.BorderVNP.RoutingMessages
import OAI.Computability.BorderVNP.PackedResources
import OAI.Computability.BorderVNP.SignedVerifier
import OAI.Computability.BorderVNP.RoutingISAOrdinaryCost
import OAI.Computability.BorderVNP.CrossingCellBoxStaging
import OAI.Computability.BorderVNP.GeometryFrameEncoding
import OAI.Computability.BorderVNP.ShortenEpochProfileRecords

-- OAI/Computability/BorderVNP/ShortenDenseSiteEpoch.lean
section

/-!
# Site shortening on the actual public rows and chosen terminal motions

One schedule fixes the finite stage bins, compiled frame selectors, terminal
motion catalog, congruence drop, fan-in, potential weight and error term.
For every permitted absolute level, every specified row order and valid
compiled selection produces its own normalized program. Every minimizing
final motion yields a site execution of that same program with the exact
formal tensor and the bounds of (6.1).
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Epoch.Round Cover Cover.Frame Shortening Packing Catalog Adaptive Filter
open scoped Classical Topology BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}

namespace SiteSchedule

variable (S : SiteSchedule e) (d : ℕ) (P : Type) (bits : P → ℕ)

/-- The prepared public program installs precisely the requested source labels,
whole-pack samples, incoming slot order and saved outgoing slots. -/
def HasPrograms : Prop :=
  Nonempty (S.Selections d P bits) ∧
    ∀ (before : S.InputRows d P bits) (after : S.OutputRows d P bits) (sel : S.Selections d P bits),
      ∃ M : SiteMachine S d P bits, M.before = before ∧ M.after = after ∧ M.select = sel

variable {d P bits} [Fintype P]

/-- Each input tuple has its genuine subdivided leaves, and the site output may
use any specified true minimizing final motion on each attained histogram. -/
def RunsInputs (M : SiteMachine S d P bits) : Prop :=
  ∀ (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget),
    ∃ flat : Fin (S.fanIn^S.rounds) → S.State d P bits 0,
      ∀ (σ : M.F.Hist flat → Cube D → Fin S.motions),
        (∀ i, S.Minimizes (M.F.terminal flat i) (σ i)) →
        ∃ run : SiteExecution S M input route, run.flat = flat ∧ HEq run.selected σ

omit [Fintype P] in
/-- The finite terminal score always has a minimizing product motion. -/
theorem exists_minimum (p : PlacedPack D P bits K (Cube D) (S.level d S.rounds)) :
    ∃ σ, S.Minimizes p σ := by
  have := S.hasMotion
  let f := fun σ => terminalScore p.pack (S.terminalMove p σ) p.active
  obtain ⟨σ,_,hs⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨σ,fun τ => hs τ (Finset.mem_univ τ)⟩

/-- The specified public choices admit a complete physical execution for any
tuple of input packs, without postulating a successful terminal selector. -/
theorem RunsInputs.exists_run {M : SiteMachine S d P bits} (runs : S.RunsInputs M)
    (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget) :
    Nonempty (SiteExecution S M input route) := by
  obtain ⟨flat,exec⟩ := runs input route
  choose σ hσ using fun i : M.F.Hist flat => S.exists_minimum (M.F.terminal flat i)
  obtain ⟨run,_,_⟩ := exec σ hσ
  exact ⟨run⟩

end SiteSchedule

set_option maxHeartbeats 1300000 in
/-- Fully quantified public site epoch with a single finite schedule before
the absolute level, every network and every field entry. Its programs retain
the source selectors and use the dense slot order supplied by the caller. -/
theorem exists_site_executions (e : PaidIdentity K D m) (hm : 0 < m) :
    ∃ S : SiteSchedule e, ∀ d ≥ S.floor, ∀ (P : Type) [Fintype P] (bits : P → ℕ),
      S.HasPrograms d P bits ∧ ∀ M : SiteMachine S d P bits, S.RunsInputs M := by
  obtain ⟨S,hs⟩ := exists_enriched_executions e hm
  refine ⟨S,?_⟩
  intro d hd P fp bits
  obtain ⟨fits,leaves,enriched⟩ := hs d hd
  let source := S.source
  let high := S.high d
  have hk := S.positiveFanIn
  constructor
  · refine ⟨⟨fun i c => ?_⟩,?_⟩
    · exact ((source.pattern i).exists_selectionAt (source.stepDepth S.last high i) (fits.2 i) hk
        (fun j => (c j).val) (fun j => (c j).property)).some
    · intro before after sel
      obtain ⟨F,names,measure,receipt,stored⟩ := source.program_selected S.last high before after hk fits.2 sel
      exact ⟨⟨before,after,sel,F,names,measure,fun i c => (receipt i c).1,fun i c => (receipt i c).2,stored⟩,
        rfl,rfl,rfl⟩
  · intro M input route
    obtain ⟨flat,initial,orig,oldCost,oldRoutes⟩ := leaves input route
    refine ⟨flat,?_⟩
    intro σ hmin
    let view := fun j (p : S.State d P bits j) => p.val
    obtain ⟨out⟩ := enriched view M.F (fun p => p.property) M.measured M.saveNames flat initial σ hmin
    refine ⟨⟨flat,initial,orig,oldRoutes,σ,hmin,out.out,out.origins,out.charges,out.first,?_,?_⟩,rfl,HEq.rfl⟩
    · intro i
      rw [← funext oldCost]
      exact out.bound i
    · intro x
      rw [← funext orig]
      exact out.tensor x

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedDenseFactory.lean
section

/-! # Public packing factory for the actual sorted cable directories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PhysicalEpochs.Factory

open Crossing Cover Epoch Epoch.Round Shortening
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}

namespace Dense



variable (S : PackedHistoryCircuit.Normalized.SiteSchedule e)

/-- The level-specific sorted machine precedes each child tuple. Its run
keeps the actual directory, histograms and attained minimizing terminal move. -/
structure Programs where
  /-- Fixed public schedule with its true sorted rows and finite stage choices. -/
  machine : ∀ d ≥ S.floor, ∀ (P : Type) [Fintype P] (bits : P → ℕ),
    PackedHistoryCircuit.Normalized.SiteMachine S d P bits
  /-- Same public machine evaluated at each legal child tuple. -/
  run : ∀ d (hd : d ≥ S.floor) (P : Type) [Fintype P] (bits : P → ℕ)
    (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget),
    PackedHistoryCircuit.Normalized.SiteExecution S (machine d hd P bits) input route

/-- The public program can use the specified row requests and selections
from the compiler. Subsequent quantitative and tagged proofs work on those
actual machines and their selected executions. -/
theorem exists_programs
    (cert : ∀ d ≥ S.floor, ∀ (P : Type) [Fintype P] (bits : P → ℕ),
      S.HasPrograms d P bits ∧ ∀ M : PackedHistoryCircuit.Normalized.SiteMachine S d P bits, S.RunsInputs M)
    (before : ∀ d ≥ S.floor, ∀ (P : Type) [Fintype P] (bits : P → ℕ), S.InputRows d P bits)
    (after : ∀ d ≥ S.floor, ∀ (P : Type) [Fintype P] (bits : P → ℕ), S.OutputRows d P bits)
    (sel : ∀ d ≥ S.floor, ∀ (P : Type) [Fintype P] (bits : P → ℕ), S.Selections d P bits) :
    ∃ U : Programs S, ∀ d hd P (fp : Fintype P) bits,
      (@U.machine d hd P fp bits).before = @before d hd P fp bits ∧
      (@U.machine d hd P fp bits).after = @after d hd P fp bits ∧
      (@U.machine d hd P fp bits).select = @sel d hd P fp bits := by
  let choose := fun d hd P (fp : Fintype P) bits =>
    (@cert d hd P fp bits).1.2 (@before d hd P fp bits) (@after d hd P fp bits) (@sel d hd P fp bits)
  let U : Programs S := ⟨fun d hd P fp bits => (choose d hd P fp bits).choose,
    fun d hd P fp bits input route =>
      (PackedHistoryCircuit.Normalized.SiteSchedule.RunsInputs.exists_run S
        ((@cert d hd P fp bits).2 _) input route).some⟩
  exact ⟨U,fun d hd P fp bits => (choose d hd P fp bits).choose_spec⟩

end Dense

/-- Physical outer factory using the real normalized histogram expansion.
No change of scalar field or replacement of the sorted cable order occurs. -/
noncomputable def ofDenseSchedule {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
    (program : Dense.Programs S) : Factory D K where
  L := S.budget
  hL := S.budget_pos
  generators := S.generators
  stages := S.rounds
  stages_pos := S.rounds_pos
  k := S.fanIn
  k_two := S.fanIn_two
  drop := S.drop
  floor := S.floor
  weight := S.weight
  weight_pos := S.weight_pos
  E := S.error
  E_pos := S.error_pos
  choose d hd _ _ _ input route := (program.run d hd _ _ input route).expansion

end Packing.PhysicalEpochs.Factory

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenEpochRoundDenseExecutionRecords.lean
section

/-!
# Record certificates on the actual publicly normalized site execution

The fixed source path contributes the record factor of each selected dense
physical stage. The machine contributes the concrete destination numbering
of each true histogram. Both per-tile assertions are evaluated on those
same physical states, with the original leaf records supplied independently
at each occurrence.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open BorderVNP.Cover BorderVNP.Crossing BorderVNP.Shortening BorderVNP.Epoch BorderVNP.Epoch.Round
open BorderVNP.Shortening.Adaptive
open scoped Classical BorderVNP.Epoch.Cube

attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}

namespace SiteSchedule

/-- Uniform per-tile record multiplier fixed before the layout, level, field entries or ordinal. -/
noncomputable def recordFactor (S : SiteSchedule e) :=
  epochRecordFactor (Cube D) S.budget S.radius (fun i => (S.source.pattern i).record*S.fanIn) S.finalCap

/-- The input stage occupies exactly the prescribed higher congruence level. -/
theorem start_level (S : SiteSchedule e) (d : ℕ) : S.level d 0 = S.high d := by
  let w := fun i => (S.source.pattern i).word
  change Levels.level w (S.high d-S.drop) S.last 0 = _
  rw [Levels.start]
  change S.high d-S.drop+S.drop = S.high d
  unfold high
  omega

end SiteSchedule

namespace SiteExecution

variable {S : SiteSchedule e} {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Mch : SiteMachine S d P bits}
  {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
  {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
  (run : SiteExecution S Mch input route)

/-- The original input record maps on the actual site network passed to the subdivision. -/
def inputFields (fields : ∀ i, RecordData (input i).layout) (i : Fin (S.fanIn^S.rounds)) :
    RecordData (run.initialSites i).pack.layout :=
  cast (congrArg (fun p : Pack D P bits K => RecordData p.layout) (run.originalPack i).symm) (fields i)

/-- The real record maps installed on the ordinary flat network of this original histogram ordinal. -/
noncomputable def recordFields (fields : ∀ i, RecordData (input i).layout) (q : Mch.F.Hist run.flat) :
    RecordData (flattenPack S.rounds (Mch.F.terminal run.flat q).pack).layout :=
  let r := Mch.F.siteRecords Mch.saveNames run.flat run.initialSites (run.inputFields fields) q
  ⟨r.prior,r.payload⟩

/-- Transfer the stated original per-tile cap through the actual starting route equality. -/
theorem inputFields_bound (fields : ∀ i, RecordData (input i).layout) (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M) :
    ∀ i t, @localRecords D (Port S.fanIn P 0) (portFintype (P := P)) (width bits S.fanIn 0)
      (run.initialSites i).pack.layout ex (run.inputFields fields i).prior (run.inputFields fields i).payload
      (fun v => reduceMove (S.level d 0) ((run.initialSites i).routes.origin v) = t) ≤ M := by
  intro i
  exact RecordData.transfer_site_cap (S.start_level d) (run.originalPack i) (run.originalRoutes i) (fields i) ex M
    (fun t => by
      have heq : (portFintype (P := P) (k := S.fanIn) (b := 0) : Fintype P) = ‹Fintype P› := Subsingleton.elim _ _
      change @localRecords D P (portFintype (P := P) (k := S.fanIn) (b := 0)) bits (input i).layout ex
        (fields i).prior (fields i).payload (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M
      rw [heq]; exact hm i t)

/-- Uniform terminal bound on the installed public and expanded fields of the same flat
summands as the exact normalized tensor expansion. -/
theorem recordCertificate (fields : ∀ i, RecordData (input i).layout) (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M) :
    ∀ (q : Mch.F.Hist run.flat) t, 1+localRecords (flattenPack S.rounds (Mch.F.terminal run.flat q).pack).layout ex
      (run.recordFields fields q).prior (run.recordFields fields q).payload
      (fun v => reduceMove (d+1) ((run.out q).routes.flatten.origin v) = t) ≤ S.recordFactor*(1+M) := by
  intro q t
  exact Mch.F.siteRecords_bound Mch.saveNames (fun i => (S.source.pattern i).record) Mch.records
    run.flat run.initialSites (run.inputFields fields) ex M (run.inputFields_bound fields ex M hm) q (run.out q) t

/-- The retained fields on the ordinary external-slot layout at the execution's own
enumerated public summand number. -/
noncomputable def expansionRecords (fields : ∀ i, RecordData (input i).layout) (j : Fin run.expansion.terms) :
    RecordData (run.expansion.pack j).layout := run.recordFields fields (run.enum j)

/-- Both record modes obey the fixed multiplier on the same finite enumeration of the
ordinary site packs that appears in the execution's tensor identity. -/
theorem expansionRecords_bound (fields : ∀ i, RecordData (input i).layout) (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M) :
    ∀ (j : Fin run.expansion.terms) t, 1+localRecords (run.expansion.pack j).layout ex
      (run.expansionRecords fields j).prior (run.expansionRecords fields j).payload
      (fun v => reduceMove (d+1) ((run.expansion.routes j).origin v) = t) ≤ S.recordFactor*(1+M) :=
  fun j => run.recordCertificate fields ex M hm (run.enum j)

/-- The same cap throughout every original normalized physical subtree, counting the
actual records installed by its selected cuts and second row numberings. -/
theorem intermediateRecordCertificate (fields : ∀ i, RecordData (input i).layout) (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M)
    (n : ℕ) (hn : n ≤ S.rounds) (pick : Fin (S.fanIn^n) → Fin (S.fanIn^S.rounds))
    (q : Mch.F.FlatHist n hn (run.flat ∘ pick)) :
    RecordsWithin (Mch.F.flatPack n hn (run.flat ∘ pick) q)
      (Mch.F.replayRecords Mch.saveNames n hn (run.flat ∘ pick)
        (fun i => (run.initialSites (pick i)).installedData (run.inputFields fields (pick i))) q) ex
      (S.recordFactor*(1+M)) :=
  Mch.F.intermediateSiteRecords_bound Mch.saveNames (fun i => (S.source.pattern i).record) Mch.records S.finalCap
    run.flat run.initialSites (run.inputFields fields) ex M (run.inputFields_bound fields ex M hm) n hn pick q

end SiteExecution
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSpecializedDenseSiteEpoch.lean
section

/-! # Cross-field replay on the physical dense site epoch

The reference field determines every sorted cable slot, sample selector and minimizing
terminal motion. Independent input tags and a relation-preserving specialization of
the crossing entries are installed on those same layouts. The summation uses the
execution's own enumeration of dense histories.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.DenseSiteReplay

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing
open PackedHistoryCircuit.Normalized
open scoped Classical BigOperators BorderVNP.Epoch.Cube
open private sameStorage from OAI.Computability.BorderVNP.CellPrivateProcedure
attribute [local instance] portFintype

variable {D m d exp : ℕ} [NeZero D] {K E Team Param Gadget P : Type} [Field K] [Field E]
  [Fintype Team] [Fintype Param] [Fintype P] {bits : P → ℕ}
  {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {M : PackedHistoryCircuit.Normalized.SiteMachine S d P bits}
  {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
  {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
  (run : PackedHistoryCircuit.Normalized.SiteExecution S M input route)

/-- Install independent scalar tags through the equality subdivision of the actual leaf. -/
noncomputable def installed (i : Fin (S.fanIn^S.rounds)) (t : Tracked Team Param Gadget exp (input i).layout) :
    Tracked Team Param Gadget exp (run.flat i).val.pack.layout := by
  let data := run.initialSites i
  let original := sameStorage (congrArg Pack.layout (run.originalPack i).symm)
  let saved := sameStorage (congrArg (fun p => p.pack.layout) data.realizes.symm)
  exact saved.tracked ((original.tracked t).subdivide (data.routes.routes S.radius))

/-- The subdivision preserves the evaluated leaf polynomial, for every external assignment. -/
theorem installed_tensor (i : Fin (S.fanIn^S.rounds)) (t : Tracked Team Param Gadget exp (input i).layout)
    (values : Gadget → E) (x : Ports bits) :
    ((installed run i t).valued values).tensor x = (t.valued values).tensor x := by
  let data := run.initialSites i
  let original := sameStorage (congrArg Pack.layout (run.originalPack i).symm)
  let saved := sameStorage (congrArg (fun p => p.pack.layout) data.realizes.symm)
  exact (saved.tracked_tensor _ values x).trans
    (((original.tracked t).subdivide_tensor (data.routes.routes S.radius) values x).trans
      (original.tracked_tensor t values x))

/-- The public stage sends each edge to the dense rank of its actual stored row number. -/
noncomputable def storage (M : PackedHistoryCircuit.Normalized.SiteMachine S d P bits) : DenseReplay.Saved M.F :=
  fun i c q => by
    change Storage ((M.F.stage i c).result e q).pack.layout (M.F.advance i c q).val.pack.layout
    rw [M.stored i c q]
    exact Storage.dense _ (M.after i c (M.F.stage i c) q).number

variable (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (t : ∀ i, Tracked Team Param Gadget exp (input i).layout)

/-- Tagged specialized summand at the finite ordinal of the true stored and flattened
reference site layout, preserving the same row-major external ports and unary labels. -/
noncomputable def term (j : Fin run.expansion.terms) :
    Tracked (Fin (S.fanIn^S.rounds) × Team) Param Gadget exp (run.expansion.pack j).layout :=
  Replay.publicFlat M.F.system (fun _ a => a.val.pack.layout)
    (DenseReplay.move M.F y hy pos (storage M)) S.rounds le_rfl run.flat
    (fun i => installed run i (t i)) (run.enum j)

/-- Evaluate the actual finite set of stored histories on independent tagged leaves
in the specialization field. No geometric choices are made over that field. -/
theorem sum_terms (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (x : Ports (fun p : Fin (S.fanIn^S.rounds) × P => bits p.2)) :
    (∏ i, ((t i).valued values).tensor (fun p => x (i,p))) =
      ∑ j, ((term run y hy pos t j).valued values).tensor x := by
  let leaf := fun i => installed run i (t i)
  refine Eq.trans (Finset.prod_congr rfl fun i _ => (installed_tensor run i (t i) values (fun p => x (i,p))).symm) ?_
  refine (Replay.publicFlat_sum M.F.system (fun _ a => a.val.pack.layout)
    (DenseReplay.move M.F y hy pos (storage M)) values (DenseReplay.move_exact M.F y hy pos (storage M) values lookup)
    S.rounds le_rfl run.flat leaf x).trans ?_
  exact (run.enum.sum_comp (fun q => ((Replay.publicFlat M.F.system (fun _ a => a.val.pack.layout)
    (DenseReplay.move M.F y hy pos (storage M)) S.rounds le_rfl run.flat leaf q).valued values).tensor x)).symm

variable (values : Gadget → E)

/-- Use the original site coordinates on the independently valued leaf. -/
noncomputable def inputRoutes (i : Fin (S.fanIn^S.rounds)) :
    SiteRoutes ((t i).valued values) (Cube D) (S.high d) S.budget :=
  (route i).withTables ((t i).valued values).table

/-- Use the reference minimizing motion and actual stored endpoint addresses on the
specialized output. Only the scalar tables have been installed from the specialization. -/
noncomputable def outputRoutes (j : Fin run.expansion.terms) :
    SiteRoutes ((term run y hy pos t j).valued values) (Cube D) (d+1) S.budget :=
  (run.expansion.routes j).withTables ((term run y hy pos t j).valued values).table

/-- Width and spatial concentration are measured on the same true terminal routes. -/
theorem output_measurements (j : Fin run.expansion.terms) :
    let r := outputRoutes run y hy pos t values j
    let shadow := M.F.terminal run.flat (run.enum j)
    r.nonlocalWidth = (run.expansion.routes j).nonlocalWidth ∧
      r.incidenceConcentration = (run.expansion.routes j).incidenceConcentration ∧
      r.nonlocalWidth ≤ S.finalWidth*shadow.length ∧ r.incidenceConcentration ≤ S.finalConcentration*shadow.concentration :=
  ⟨rfl,rfl,(run.out (run.enum j)).width_le,(run.out (run.enum j)).concentration_le⟩

/-- The reference potential inequality applies without changing the density order,
calibrated saving, selected motion or the absolute epoch level. -/
theorem potential_bound (j : Fin run.expansion.terms) :
    (outputRoutes run y hy pos t values j).potential S.weight / (S.fanIn:ℝ)^S.rounds ≤
      maximumLeaf S.positiveFanIn id (fun i => (inputRoutes (route := route) t values i).potential S.weight)/2 +
        S.error*Fintype.card (Cube D → Deck (S.high d+1)) := run.expansion.bound j

/-- Both sparse and expanded input record fields obey the same calibrated bound on
the identical output enumeration and physical row order. -/
theorem records_bound (fields : ∀ i, RecordData (input i).layout) (ex : Bool) (cap : ℕ)
    (hm : ∀ i u, localRecords ((t i).valued values).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high d) ((inputRoutes (route := route) t values i).origin v) = u) ≤ cap) :
    ∀ (j : Fin run.expansion.terms) u,
      1+localRecords ((term run y hy pos t j).valued values).layout ex
        (run.expansionRecords fields j).prior (run.expansionRecords fields j).payload
        (fun v => reduceMove (d+1) ((outputRoutes run y hy pos t values j).origin v) = u) ≤
        S.recordFactor*(1+cap) :=
  run.expansionRecords_bound fields ex cap hm

end Diagonal.CellEntries.DenseSiteReplay

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalSewDenseFactory.lean
section

/-! # Site ancestry on the actual dense site schedule and every outer branch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Adaptive Packing Packing.PhysicalEpochs Cover Epoch Epoch.Round CellEntries
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m d : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
    {M : PackedHistoryCircuit.Normalized.SiteMachine S d P bits}
    {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
    (run : PackedHistoryCircuit.Normalized.SiteExecution S M input route)

/-- Installation in the dense site machine keeps each original vertex
through the measured equality subdivision of that particular input pack. -/
noncomputable def denseInstalledHosts (i : Fin (S.fanIn^S.rounds)) :
    Retains (input i).layout (run.flat i).val.pack.layout := by
  let data := run.initialSites i
  let original := Retains.ofEq (congrArg Pack.layout (run.originalPack i).symm)
  let stored := Retains.ofEq (congrArg (fun p => p.pack.layout) data.realizes.symm)
  exact original.trans ((Retains.subdivide data.pack.layout (data.routes.routes S.radius)).trans stored)

/-- The complete dense site epoch keeps the original flat tuple's host
addresses on each of its actual sorted and stored output networks. -/
noncomputable def denseEpochHosts (j : Fin run.expansion.terms) :
    Retains (parallelPacks input).layout (run.expansion.pack j).layout :=
  (Retains.parallel (denseInstalledHosts run)).trans
    (normalizedHosts M.F (DenseSiteReplay.storage M) run.flat (run.enum j))

variable (program : Factory.Dense.Programs S) {start T : ℕ}
    (deep : (Factory.ofDenseSchedule program).floor+1+(Factory.ofDenseSchedule program).drop*T ≤ start)

/-- The chosen active outer profile is the finite output of the physical
dense machine on that tuple. -/
noncomputable def denseFactoryStepHosts : FactoryStepHosts (bits := bits) (Factory.ofDenseSchedule program) deep := by
  intro n hn child
  unfold Factory.epoch
  rw [dite_eq_left hn]
  let F := Factory.ofDenseSchedule program
  let actual := program.run _ (F.levels deep hn).1 _ _ (fun i => (child i).pack)
    (fun i => reindexRoutes (F.levels deep hn).2.2.symm (child i).route)
  exact denseEpochHosts actual

/-- The retained vertex map for every attained profile history of the
actual dense factory, on its true flattened terminal network. -/
noncomputable def denseOuterHosts (bottom : (Factory.ofDenseSchedule program).State bits start 0)
    (q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index) :
    Retains (parallelPacks (fun _ : Fin ((Factory.ofDenseSchedule program).fan^T) => bottom.pack)).layout
      (flattenPack T (((Factory.ofDenseSchedule program).histories deep bottom T).term q).pack).layout :=
  factoryOuterHosts (Factory.ofDenseSchedule program) deep (denseFactoryStepHosts program deep) bottom q

variable (bottom : (Factory.ofDenseSchedule program).State bits start 0)
variable (q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index)

/-- The actual final cover tile at which this original bottom box is located. -/
noncomputable def denseOriginTile (i : Fin ((Factory.ofDenseSchedule program).fan^T)) (v : bottom.pack.layout.Site) :=
  let F := Factory.ofDenseSchedule program
  let state := (F.histories deep bottom T).term q
  reduceMove (F.depth start T) (state.route.origin ((denseOuterHosts program deep bottom q).site ⟨i,v⟩))

/-- Delivery to the final host of an original grouped port uses the same
tile as delivery to its original private box. -/
theorem denseOriginTile_attach (i : Fin ((Factory.ofDenseSchedule program).fan^T)) (p : P) :
    let F := Factory.ofDenseSchedule program
    let state := (F.histories deep bottom T).term q
    denseOriginTile program deep bottom q i (bottom.pack.layout.attach p) =
      reduceMove (F.depth start T) (state.route.origin ((flattenPack T state.pack).layout.attach (i,p))) := by
  let hosts := denseOuterHosts program deep bottom q
  let state := ((Factory.ofDenseSchedule program).histories deep bottom T).term q
  exact congrArg (fun v => reduceMove _ (state.route.origin v)) (hosts.attach (i,p)).symm

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalDenseTerminal.lean
section

/-! # Replay over all outer epochs of the sorted physical factory

The dense programs and their reference-field geometry are fixed before the scalar
specialization. Local expansions use the stored sorted cable order. The outer replay
then sums precisely the factory's public histories and the independent hidden
choices of all its bottom bundles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.DenseTerminal

open Crossing Shortening Adaptive Packing Packing.PhysicalEpochs Epoch Epoch.Round Cover
open scoped BigOperators Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m exp : ℕ} [NeZero D] {K E P Team Param Gadget Hidden : Type}
  [Field K] [Field E] [Fintype P] [Fintype Team] [Fintype Param]
  {bits : P → ℕ} {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
  (program : Factory.Dense.Programs S)


variable {start T : ℕ} (deep : (Factory.ofDenseSchedule program).floor+1+(Factory.ofDenseSchedule program).drop*T ≤ start)

/-- The particular dense site execution underlying this active factory node. -/
noncomputable abbrev execution {t : ℕ} (ht : t < T) (child : Fin (Factory.ofDenseSchedule program).fan → (Factory.ofDenseSchedule program).State bits start t) :=
  program.run ((Factory.ofDenseSchedule program).depth start (t+1)-1) ((Factory.ofDenseSchedule program).levels deep ht).1
    (Port (Factory.ofDenseSchedule program).fan P t) (width bits (Factory.ofDenseSchedule program).fan t) (fun i => (child i).pack)
    (fun i => reindexRoutes ((Factory.ofDenseSchedule program).levels deep ht).2.2.symm (child i).route)

/-- Enumerate the team ports at epoch `n` by child indices and then by the original team. -/
noncomputable local instance {n : ℕ} : Fintype (Port (Factory.ofDenseSchedule program).fan Team n) := Replay.batchFinite (Factory.ofDenseSchedule program).fan Team n

variable (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget)

/-- The tagged summands are taken from the original factory node's finite output
ordinal, using the chosen dense saved rows for every internal shortening step. -/
noncomputable def emit (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget) :
    FactoryReplay.Emit (Team := Team) (Param := Param) (Gadget := Gadget) (exp := exp) (bits := bits) (Factory.ofDenseSchedule program) deep :=
  by
    intro t ht child tagged j
    letI : Fintype (Port (Factory.ofDenseSchedule program).fan P t) := portFintype
    exact DenseSiteReplay.term (execution program deep ht child) y hy pos tagged j

/-- Local arithmetic replay on the same finite output indices as the factory's
width and site concentration estimates. -/
theorem correct (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (t : ℕ) (ht : t < T) (child : Fin (Factory.ofDenseSchedule program).fan → (Factory.ofDenseSchedule program).State bits start t)
    (tagged : ∀ i, Tracked (Port (Factory.ofDenseSchedule program).fan Team t) Param Gadget exp (child i).pack.layout)
    (x : Ports (width bits (Factory.ofDenseSchedule program).fan (t+1))) :
    (∏ i, ((tagged i).valued values).tensor (fun p => x (i,p))) =
      ∑ j, ((emit program deep y hy pos t ht child tagged j).valued values).tensor x := by
  let : Fintype (Port (Factory.ofDenseSchedule program).fan P t) := portFintype
  exact DenseSiteReplay.sum_terms (execution program deep ht child) y hy pos tagged values lookup x

variable [Fintype Hidden] (bottom : (Factory.ofDenseSchedule program).State bits start 0)
    (base : Hidden → Tracked Team Param Gadget exp bottom.pack.layout)

/-- Conditioned parameter polynomial and unary positions on the complete actual
outer history, with its specified independent bottom assignments. -/
noncomputable def terminal (q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index) (z : Fin ((Factory.ofDenseSchedule program).fan^T) → Hidden) :
    Tracked (Port (Factory.ofDenseSchedule program).fan Team T) Param Gadget exp (((Factory.ofDenseSchedule program).histories deep bottom T).term q).pack.layout :=
  FactoryReplay.terminal (Factory.ofDenseSchedule program) deep (emit program deep y hy pos) bottom base q z

/-- The product of the bottom polynomial sums is the full sum over the reference
factory's actual terminal histories and all independent bottom choices, interpreted
in the scalar field of this branch. -/
theorem terminal_sum (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (x : Ports (fun q : Fin ((Factory.ofDenseSchedule program).fan^T) × P => bits q.2)) :
    (∏ i, ∑ z : Hidden, ((base z).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ∑ z, ((terminal program deep y hy pos bottom base q z).flat.valued values).tensor x :=
  FactoryReplay.terminal_sum (Factory.ofDenseSchedule program) deep (emit program deep y hy pos) values
    (correct program deep y hy pos values lookup) bottom base x

end Diagonal.CellEntries.DenseTerminal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedDenseEpochRecords.lean
section

/-! # Retained metadata of the public sorted outer history

Every selected physical tuple uses the specific normalized machine, before
and after cable orders, and terminal motion saved by the factory. Its actual
record fields satisfy the local resource bound across all outer epochs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PhysicalEpochs.ExecutedRecords

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive
open scoped Classical
open private cap_reindex from OAI.Computability.BorderVNP.CellPrivateProcedure
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
variable (U : Factory.Dense.Programs S) {start T : ℕ}
variable (deep : S.floor+1+S.drop*T ≤ start)

set_option maxHeartbeats 1000000 in
/-- Retained input metadata, new histogram boxes, and final motion are those
of this exact site execution with its two public row orderings. -/
noncomputable def denseRecordStep (t : ℕ)
    (child : Fin (S.fanIn^S.rounds) → (Factory.ofDenseSchedule U).State bits start t)
    (data : ∀ i, RecordData (child i).pack.layout) :
    (Factory.ofDenseSchedule U).RecordStep child data ((Factory.ofDenseSchedule U).epoch deep t child) S.recordFactor := by
  let F := Factory.ofDenseSchedule U
  change F.RecordStep child data (F.epoch deep t child) S.recordFactor
  by_cases ht : t < T
  · let input := fun i => (child i).pack
    let route := fun i => reindexRoutes (F.levels deep ht).2.2.symm (child i).route
    let actual := U.run _ (F.levels deep ht).1 _ _ input route
    let H := actual.expansion
    let Z : ProfileSum (F.State bits start (t+1)) :=
      ⟨Fin H.terms,inferInstance,fun j => ⟨H.pack j,reindexRoutes (F.levels deep ht).2.1 (H.routes j)⟩⟩
    rw [show F.epoch deep t child = Z from dite_eq_left ht]
    refine ⟨actual.expansionRecords data,?_⟩
    intro ex B hc j
    have hchild (i) := (cap_reindex (child i).route (F.levels deep ht).2.2.symm (data i) ex B).mpr (hc i)
    have hfan : 0 < F.fan := pow_pos S.positiveFanIn _
    have hpos := hchild ⟨0,hfan⟩ 1
    have hB : 1+(B-1) = B := by omega
    let tested (f : Fintype (Port F.fan P (t+1))) := @SiteCap D K _ _ f _ _ _ _
      (Z.term j).pack (Z.term j).route (actual.expansionRecords data j) ex (S.recordFactor*B)
    apply (congrArg tested (Subsingleton.elim (portFintype (P := P) (k := F.fan) (b := t+1))
      (instFintypeProd (Fin F.fan) (Port F.fan P t)))).mpr
    apply (cap_reindex (H.routes j) (F.levels deep ht).2.1 _ ex _).mpr
    intro tile
    have bound := actual.expansionRecords_bound data ex (B-1) (fun i x => by
      apply Nat.le_sub_of_add_le
      rw [Nat.add_comm]
      exact hchild i x) j tile
    rwa [hB] at bound
  · let Z : ProfileSum (F.State bits start (t+1)) := ⟨Empty,inferInstance,Empty.elim⟩
    rw [show F.epoch deep t child = Z from dite_eq_right ht]
    exact ⟨fun j => Empty.elim j,fun _ _ _ j => Empty.elim j⟩

/-- Both modes on the actual original metadata retained by each final
sorted history are bounded by the fixed normalized record factor per epoch. -/
theorem denseHistoryRecords_bound (bottom : (Factory.ofDenseSchedule U).State bits start 0)
    (base : RecordData bottom.pack.layout) (ex : Bool) (B : ℕ) (hbase : SiteCap bottom.route base ex B)
    (t : ℕ) (j : ((Factory.ofDenseSchedule U).histories deep bottom t).Index) :
    SiteCap (((Factory.ofDenseSchedule U).histories deep bottom t).term j).route
      ((Factory.ofDenseSchedule U).historyRecords deep (denseRecordStep U deep) bottom base t j) ex (S.recordFactor^t*B) :=
  (Factory.ofDenseSchedule U).historyRecords_bound deep (denseRecordStep U deep) bottom base ex B hbase t j

end Packing.PhysicalEpochs.ExecutedRecords

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalSewDenseSum.lean
section

/-! # The post-sew expansion on the very dense schedule used by the public allocator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.PhysicalEpochs Packing.DeckGrid
open CellEntries TeamContraction ParseBatch
open scoped BigOperators Classical

variable {D m : ℕ} [NeZero D] {K E : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} (program : Factory.Dense.Programs S)
    {R r t pins link inner n : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {start T copies : ℕ}
    (deep : (Factory.ofDenseSchedule program).floor+1+(Factory.ofDenseSchedule program).drop*T ≤ start)
    (count : (Factory.ofDenseSchedule program).fan^T*copies = R+1)
    (bottom : (Factory.ofDenseSchedule program).State (fun _ : Fin (GridHosts.tileCount axes gridDepth) =>
      copies*GridHosts.inputBlockWidth r n axes gridDepth) start 0)
    (installed : bottom.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)
    {Team Param Gadget Hidden : Type} [Fintype Team] [Fintype Param] [Fintype Hidden] {exp : ℕ}
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (base : Hidden → Tracked Team Param Gadget exp bottom.pack.layout)

section

/-- Unary slot owners after the complete public tree of dense epochs. -/
noncomputable local instance denseSewnOwnerFinite {j : ℕ} :
    Fintype (Port (Factory.ofDenseSchedule program).fan Team j) :=
  Replay.batchFinite (Factory.ofDenseSchedule program).fan Team j

/-- The exact tagged network with the dense allocator's real row order, the
physical paired cables and one remaining input word per team and initial site. -/
noncomputable def denseSewnTerm (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index)
    (z : Fin ((Factory.ofDenseSchedule program).fan^T) → Hidden) :=
  factorySewnTerm (Factory.ofDenseSchedule program) G axes gridDepth order position deep count bottom
    installed (denseOuterHosts program deep bottom) (DenseTerminal.terminal program deep y hy pos bottom base)
    hg q z

/-- The exact post-sew formula on the dense, input-sorted profile histories.
The grouped input and the delivered words are those of the physical
processor layout. The original port owners travel through the actual
subdivisions, input sorts, profile insertions and subsequent dense saves. -/
theorem sum_dense_sewn (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth) (pin : Fin pins → Bool)
    (bank : Ports (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) =>
      GridHosts.inputBlockWidth r n axes gridDepth))
    (delivered : ∀ p, let a := freeLane hg (GridHosts.gridRoom G Fintype.card_pos) p
      bank a.1 a.2 = freeBits G pin p) :
    (∑ ext : Exterior R r link → Bool, ∏ i : Fin ((Factory.ofDenseSchedule program).fan^T), ∑ z : Hidden,
      ((base z).valued values).tensor (fun p =>
        factoryInputs (Factory.ofDenseSchedule program) G axes gridDepth count pin ext (i,p))) =
      ∑ q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index,
        ∑ z : Fin ((Factory.ofDenseSchedule program).fan^T) → Hidden,
          ((denseSewnTerm program G axes gridDepth order position deep count bottom installed
            y hy pos base hg q z).valued values).tensor bank :=
  sum_factory_sewn (Factory.ofDenseSchedule program) G axes gridDepth order position deep count bottom
    installed (denseOuterHosts program deep bottom) (DenseTerminal.terminal program deep y hy pos bottom base)
    base values (DenseTerminal.terminal_sum program deep y hy pos bottom base values lookup)
    hg pin bank delivered

end
end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSewnTape.lean
section

/-! # The exact substituted parse row on the attained dense histories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.SewnTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Packing.PhysicalEpochs Cover TeamContraction
open ExternalSew ExternalSew.GridHosts VPVNP
open scoped BigOperators Classical

set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} (U : Factory.Dense.Programs S)
    {R r pins link k axes gridDepth a regs w ec width s copies T start : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs w ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)

/-- The actual registered handoff/sorter wiring with the chosen program and site literals. -/
abbrev wiring (pins : ℕ) := tapeWiring p free
  (Wires.ownerSlots (r := r) (k := regs) (w := w) (e := ec) (W := width)) pins link (k+1) fit

/-- Row-major enumeration of the original batches after these packing stages. -/
noncomputable local instance batchFinite {j : ℕ} :
    Fintype (Port (Factory.ofDenseSchedule U).fan (Fin copies × Unit) j) :=
  Replay.batchFinite (Factory.ofDenseSchedule U).fan (Fin copies × Unit) j

variable (deep : (Factory.ofDenseSchedule U).floor+1+(Factory.ofDenseSchedule U).drop*T ≤ start) (count : (Factory.ofDenseSchedule U).fan^T*copies = R+1)
    (bottom : (Factory.ofDenseSchedule U).State (fun _ : Fin (tileCount axes gridDepth) => copies*(inputBlockWidth r (k+1) axes gridDepth)) start 0)
    (installed : bottom.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => (inputBlockWidth r (k+1) axes gridDepth)) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < (inputBlockWidth r (k+1) axes gridDepth))

/-- Cast the actual zero-literal conditioned table to the public bottom
state selected by the site compiler. -/
noncomputable def base (z : Fin copies → W.Hidden position) :
    Tracked (Fin copies × Unit) (PairedParameters k s) Gadget (Nat.clog 2 (r*(2*k+1)+1)) bottom.pack.layout :=
  (W.bundle position copies z).castLayout installed.symm

/-- The compressed physical network, sewn at its retained exterior hosts.
It depends only on the public history and the original port layout. -/
noncomputable def network (q : ((Factory.ofDenseSchedule U).histories deep bottom T).Index) :
    Network D (FreeBlock R (tileCount axes gridDepth)) (fun _ => inputBlockWidth r (k+1) axes gridDepth) :=
  let L := (flattenPack T (((Factory.ofDenseSchedule U).histories deep bottom T).term q).pack).layout
  let keep := (Retains.parallel (fun _ : Fin ((Factory.ofDenseSchedule U).fan^T) =>
    Retains.ofEq installed.symm)).trans (denseOuterHosts U deep bottom q)
  let h := blockHosts (wiring p fit free pins) axes gridDepth order position
    ((Factory.ofDenseSchedule U).fan^T) copies count L keep
  h.bundle.layout.packExternal (fun _ : FreeBlock R (tileCount axes gridDepth) =>
    inputBlockWidth r (k+1) axes gridDepth) h.groupOwner

/-- The precise tagged tables after all normalized epochs, carrying the
fine-route private choices and the matched physical exterior wires. -/
noncomputable def tags (q : ((Factory.ofDenseSchedule U).histories deep bottom T).Index)
    (z : Fin ((Factory.ofDenseSchedule U).fan^T) → Fin copies → W.Hidden position) :
    Tracked (Port (Factory.ofDenseSchedule U).fan (Fin copies × Unit) T) (PairedParameters k s) Gadget
      (Nat.clog 2 (r*(2*k+1)+1)) (network U p fit position free deep count bottom installed q) :=
  denseSewnTerm U (wiring p fit free pins) axes gridDepth order position deep count bottom installed y hy pos
    (base U p fit W position bottom installed) hg q z

/-- These fully compressed and sewn terms compute the original formal
substitution on the actual installed program literals and each actual pin.
The finite scalar specialization is applied only after the whole geometry
and original fine-route assignments have been fixed. -/
theorem substituted_eq (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (pin : Fin pins → Bool) (bank : Ports (fun _ : FreeBlock R (tileCount axes gridDepth) => (inputBlockWidth r (k+1) axes gridDepth)))
    (delivered : ∀ z, let a := freeLane hg (gridRoom (wiring p fit free pins) Fintype.card_pos) z
      bank a.1 a.2 = freeBits (wiring p fit free pins) pin z) :
    substituted E k s (wiring p fit free pins).slot pin = ∑ q : ((Factory.ofDenseSchedule U).histories deep bottom T).Index,
      ∑ z : Fin ((Factory.ofDenseSchedule U).fan^T) → Fin copies → W.Hidden position,
        ((tags U p fit W position free deep count bottom installed y hy pos hg q z).valued values).tensor bank := by
  have eqv := W.tape_bottom (Factory.ofDenseSchedule U) count p fit position values free pin
  refine eqv.trans (Eq.trans ?_ (sum_dense_sewn U (wiring p fit free pins) axes gridDepth order position deep count
    bottom installed y hy pos (base U p fit W position bottom installed) values lookup hg pin bank delivered))
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro ext _
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro z _
  exact (Tracked.castLayout_tensor installed.symm (W.bundle position copies z) values _).symm

end Diagonal.CellEntries.SewnTape

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalBottomScalarCounts.lean
section

/-! # No replacement scalar occurrences in the actual private bottom checker -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Tracked

open Crossing Packing
open scoped Classical

variable {D exp : ℕ} {P Team Param Gadget : Type} [Fintype Team] [Fintype Param]
    {bits : P → ℕ} {N M : Network D P bits}

/-- Empty scalar multiplicities are preserved when the tagged tables are
installed through equality of their physical layouts. -/
theorem cast_no_gadgets (t : Tracked Team Param Gadget exp N) (eqn : N = M)
    (empty : ∀ v a x, (counters (t.tags v a x)).2 = 0) :
    ∀ v a x, (counters ((t.castLayout eqn).tags v a x)).2 = 0 := by
  cases eqn
  exact empty

variable {H A : Type} {N : Network D P (fun _ => 1)} (width : A → ℕ)
    (lane : P ↪ Σ a, Fin (width a)) (owner : A → N.Site)
    (aligned : ∀ p, owner (lane p).1 = N.attach p)
    (base : H → Tracked Team Param Gadget exp N)

/-- Concatenating copies and grouping the external tile words introduces
only existing factors and keeps every scalar multiplicity at zero. -/
theorem grouped_no_gadgets {copies : ℕ} (z : Fin copies → H)
    (empty : ∀ j v a x, (counters ((base j).tags v a x)).2 = 0)
    (v a x) : (counters ((groupedCopies width lane owner aligned base z).tags v a x)).2 = 0 :=
  repeat_no_gadgets (fun i => (base (z i)).tags) (fun i => empty (z i)) v a _

end Diagonal.CellEntries.Tracked

namespace Packing.DeckGrid.WiredWitness

open Crossing Diagonal.CellEntries Cover TeamContraction ParseBatch.Prewire
open Diagonal.ExternalSew.GridHosts
open scoped Classical

variable {D q depth R r t pins link inner n g copies : ℕ} {Edge Gadget : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {state : Fin g}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- The named grouped, routed seed checker contains precisely zero gadget
ID occurrences on every private assignment and every incident wire word. -/
theorem bundle_no_gadgets (z : Fin copies → W.Hidden position) (v a x) :
    (counters ((W.bundle (Gadget := Gadget) position copies z).tags v a x)).2 = 0 := by
  apply Tracked.grouped_no_gadgets
  intro j
  exact Tracked.cast_no_gadgets ⟨W.seedTags (Gadget := Gadget) position j,W.seedWords position j⟩
    (W.seedGrid_eq position) (W.seed_no_gadgets position j)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteTimedGeometry.lean
section

/-! # Physical geometry for the trusted private timer and the sewn parse table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP UniversalMachine TeamScales TeamContraction TeamContraction.ProcessorSlots TeamSite Filter
open private start_le from OAI.Computability.BorderVNP.ParseBatchVerifierTrees
open private log_dominates from OAI.Computability.BorderVNP.CoverLorentzFrames

/-- One team exponent suffices for every fixed processor table, including the
table with a trusted timer. All startup words, both literal copies and the actual
interior sorting edges fit, uniformly in the number of exterior teams. -/
theorem eventually_programGeometry (D : ℕ) {α ξ : ℝ} (hα : α < 3) (hξ : 0 < ξ)
    (hsmall : ξ < 3/2) (horder : ξ ≤ α) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ {pc reg args routines m g : ℕ} {Q Γ : Type} [Fintype Q]
      (_P : TeamOpcode.Program pc reg args routines) (_lib : Fin routines → Macro Q Γ m g)
      (physical : Program), ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 0 < r →
        (r : ℝ) ≤ (2 : ℝ)^((n : ℝ)^ω) → ∀ other : ℕ,
        Scale physical pc reg args α ξ r n other (logWidth r n^(D+1)) (Wires.sortExponent (block ξ n)) := by
  obtain ⟨u,hu,sites⟩ := eventually_siteGeometry D hα hξ hsmall horder
  obtain ⟨v,hv,caps⟩ := exists_common_exponent (D+1) hα hξ
  refine ⟨min u v,lt_min hu hv,?_⟩
  intro pc reg args routines m g Q Γ inst P lib physical
  let C := 2*((programPrefix physical).length+args+reg+48)
  filter_upwards [sites P lib,caps C,eventually_ge_atTop 1] with n site cap hn
  intro r hr bound other
  have geo := site r hr (admissible_smaller hn (min_le_left ..) bound) other
  have room := (cap r hr (admissible_smaller hn (min_le_right ..) bound)).1
  have wide : logWidth r n ≤ logWidth r n^(D+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (log_dominates hr hn).1 (show 1 ≤ D+1 by omega)
  apply Scale.of_reserved P lib physical geo
  exact (Nat.mul_le_mul_left 2 (start_le physical args reg r _ n hr hn wide)).trans (by rwa [← Nat.mul_assoc])

end FieldProcessor

namespace TeamSite.TimedProcessor

open VPVNP TeamContraction TeamContraction.ProcessorSlots

/-- The installed native processor and the sewn polynomial row have the same
physical wiring. Each free string includes the true globally addressed parser
header and the site data chosen after the template. -/
theorem wiringWith_eq_sewn {pc reg args routines R r w a k e : ℕ}
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc reg args routines)
    (S : SiteData R r reg args w a) (pins link : ℕ)
    (fit : fitsWith physical reg args r w a R link (k+1) e) :
    wiringWith physical P S pins link (k+1) e fit =
      Diagonal.CellEntries.SewnTape.wiring physical fit
        (fun u j => entryTail (w+1) (k+1)
          (j.val*entryStride physical (w+1) (k+1) (prefixCapacity r args reg w (k+1)+1+a) R link)
          (2^e) (S.siteBits P (k+1) e u j)) pins := rfl

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalScheduleProgramBudget.lean
section

/-! # The executable processor table and the normalized shortening recurrence -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales TeamContraction TeamContraction.ProcessorSlots TeamSite VPVNP BurstRAM
open GeometryAdviceRate (packetWords)

/-- Quantitative (6.1) iteration, at the same rounded epoch count and exterior
link budget as the physical machine. -/
def nonlocalWidthAt (τ : ℝ) (d : ℕ) (A B ε : ℝ) (n r : ℕ) : Prop :=
  ∀ I : ℕ → ℝ, I 0 ≤ A*volume τ r n*(logWidth r n:ℝ)^d →
    (∀ i < epochs τ n, I (i+1) ≤ I i/2+B*r*(n:ℝ)^(9/10:ℝ)) →
    I (epochs τ n) ≤ ε*exterior (τ/5) r n

/-- The concrete stream for the processor's true (possibly timed) table and
its private half-literal. The prefix is computed from that table's code. -/
def programStreamAt (physical : UniversalMachine.Program) (E d : ℕ) (α A : ℝ) (n r : ℕ) : Prop :=
  ∀ original gates u o b dense : ℕ, ∀ L : Packing.Directory.Layout,
    1 ≤ b → gates ≤ 4*original →
    ((original+u+o*b:ℕ):ℝ) ≤ A*r*(n:ℝ)^(93/100:ℝ)*(logWidth r n:ℝ)^d →
    L.literal = literal α n →
    let w := logWidth r n^(E+1)
    let start := freeStartWith physical r 32 64 w n
    let words := packetWords gates u o b
    let bits := words*w
    let stripe := geometryStripe L.literal bits r dense words
    JointRoom L start (FieldProcessor.freeWidth physical α 32 64 r w n) (emptyBoot start) stripe ∧
      bits ≤ r*stripe.width ∧ GeometryAdviceRate.ticks gates u o b w+bits ≤ r*width n (95/100:ℝ)

/-- Geometry for the actual supplied public table, including the trusted
private timer, and the nonlocal-width allowance for every measured history. -/
structure ProgramBudget (α τ : ℝ) (E d : ℕ) (ω : ℝ) : Prop where
  table : ∀ {pc μ g : ℕ} {Q Γ : Type} [Fintype Q]
    (_P : TeamOpcode.Program pc 64 32 8) (_lib : Fin 8 → Macro Q Γ μ g)
    (physical : UniversalMachine.Program), AdmissibleRange ω (fun n r => ∀ other : ℕ,
      FieldProcessor.Scale physical pc 64 32 α (τ/5) r n other (logWidth r n^(E+1))
        (Wires.sortExponent (block (τ/5) n)))
  stream : ∀ A : ℝ, 0 ≤ A → ∀ physical, AdmissibleRange ω (programStreamAt physical E d α A)
  nonlocalWidth : ∀ A B ε : ℝ, 0 ≤ A → 0 ≤ B → 0 < ε →
    AdmissibleRange ω (nonlocalWidthAt τ d A B ε)

theorem ProgramBudget.shrink {α τ : ℝ} {E d : ℕ} {u v : ℝ}
    (h : ProgramBudget α τ E d v) (le : u ≤ v) : ProgramBudget α τ E d u where
  table P lib physical := (h.table P lib physical).shrink le
  stream A ha physical := (h.stream A ha physical).shrink le
  nonlocalWidth A B ε ha hb hε := (h.nonlocalWidth A B ε ha hb hε).shrink le

theorem exists_programBudget {α τ : ℝ} (_ha : 0 < α) (hs : α < 1/1000)
    (ht : 0 < τ) (hts : τ < α/100) (E d : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ProgramBudget α τ E d ω := by
  obtain ⟨wp,hp,programs⟩ := FieldProcessor.eventually_programGeometry E
    (show α < 3 by linarith) (show 0 < τ/5 by positivity) (by linarith) (by linarith)
  obtain ⟨wd,hd,decay⟩ := Packing.eventually_charged_width ht (by linarith) d
  obtain ⟨ws,hws,stripes⟩ := GeometryAdviceRate.eventually_fits d (E+1) (α := α) (by linarith)
  refine ⟨min wp (min ws wd),lt_min hp (lt_min hws hd),⟨?_,?_,?_⟩⟩
  · intro pc μ g Q Γ inst P lib physical
    exact (show AdmissibleRange wp _ from programs P lib physical).shrink (min_le_left ..)
  · intro A hA physical
    apply AdmissibleRange.shrink (v := ws) _ ((min_le_right ..).trans (min_le_left ..))
    filter_upwards [stripes A 1 hA (by norm_num) physical 32 64] with n fit
    intro r hr range original gates u o b dense L hb hg size lit w start words bits stripe
    have hw : (w:ℝ) ≤ 1*(logWidth r n:ℝ)^(E+1) := by simp [w]
    obtain ⟨time,head,cap,_,endCap⟩ := fit r original gates u o b w hr range hb hg size hw
    have hstart : start ≤ L.literal/4 := lit ▸ head.le
    refine ⟨⟨?_,le_rfl,?_,?_⟩,cap,time⟩
    · change start+(literal α n-start)=L.literal
      rw [← lit]; omega
    · change start+0 ≤ L.literal/4
      omega
    · simpa only [stripe,geometryStripe,lit] using endCap
  · intro A B ε ha hb hε
    exact (show AdmissibleRange wd _ from decay A B ε ha hb hε).shrink ((min_le_right ..).trans (min_le_right ..))

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/TeamSiteTimedScaleData.lean
section

/-! # The manuscript's literal, exterior and native rows for the timed signed processor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP BurstRAM UniversalMachine TeamContraction TeamContraction.ProcessorSlots TeamScales
open TeamSiteConsistency TeamSiteEvents
open FieldProcessor (Scale freeWidth)
open scoped BigOperators Classical

variable {pc reg args routines m g teams other n w e : ℕ} {Q Γ : Type} [Fintype Q] {α ξ : ℝ}
variable (P : TeamOpcode.Program pc reg args routines) (lib : Fin routines → Macro Q Γ m g) (mark : Fin routines → Γ)
variable (geo : Scale (machine P lib mark) pc reg args α ξ teams n other w e)

/-- The actual parser header pins the logical block, burst and team cutoff to their
paper values. Its free portion follows the real trusted-clock executable prefix. -/
noncomputable def scaleData (pub : Fin (other+1) → Fin args → Word w) (regs : Fin (other+1) → Fin reg → Word w)
    (advice : Fin (other+1) → Fin teams → Bool)
    (free : Fin (other+1) → Fin teams → Fin (freeWidth (machine P lib mark) α args reg teams w n) → Bool) :
    SiteData other teams reg args w (freeWidth (machine P lib mark) α args reg teams w n) :=
  ⟨pub,⟨block ξ n,geo.baseline.blockWord⟩,⟨ticks ξ teams n,geo.baseline.tickWord⟩,
    ⟨width n (1/2),geo.baseline.capWord⟩,regs,advice,free⟩

/-- Every processor reads two full literal fields and one directed exterior field for
each other team. The size bound is independent of their chosen bits. -/
theorem scaleInput (S : SiteData other teams reg args w (freeWidth (machine P lib mark) α args reg teams w n))
    {d : ℕ} (u : Fin (other+1)) (j : Fin teams) (pin : Fin d → Bool)
    (ext : Exterior other teams (link ξ (other+1) n) → Bool) (ib hb sb : ℕ) :
    let G := wiringWith (machine P lib mark) P S d (link ξ (other+1) n) n e geo.fits
    ((G.processorFields u pin ext ib hb sb).row j).length ≤ 3*block ξ n := by
  intro G
  apply ((G.processorFields u pin ext ib hb sb).row_length j).trans_le
  let lit := entryLiteral (machine P lib mark) (w+1) n (prefixCapacity teams args reg w n+1+freeWidth (machine P lib mark) α args reg teams w n)
  change lit + ((other+1)-1)*link ξ (other+1) n + lit ≤ 3*block ξ n
  have hl : lit = literal α n := geo.literalSize
  rw [Nat.add_sub_cancel,hl]
  exact (show literal α n+other*link ξ (other+1) n+literal α n = 2*literal α n+other*link ξ (other+1) n by omega) ▸ geo.localInput

/-- One native signed execution value per team uses the true initial row bits,
the original private instruction tables with the exact `n^25` cutoff, and its
actual finite-PC start. -/
noncomputable def scaleMachine (pub : Fin args → Word w) (regs : Fin reg → Word w) (rows : Fin teams → List Bool) :
    MachineInput w (TeamOpcode.State w pc reg) :=
  ⟨P.fetch pub (macros lib (n^25+1)),⟨P.base.entry,regs⟩,(List.ofFn rows).flatten.length,
    TeamTapeInputEmit.headerWord w (List.ofFn rows).flatten⟩

/-- Exact signed contraction on the real trusted processor at a fixed admissible scale,
for every external pin and all independent data literal choices. -/
def AtScale : Prop :=
  ∀ (pub : Fin (other+1) → Fin args → Word w) (regs : Fin (other+1) → Fin reg → Word w)
    (advice : Fin (other+1) → Fin teams → Bool)
    (free : Fin (other+1) → Fin teams → Fin (freeWidth (machine P lib mark) α args reg teams w n) → Bool)
    {d : ℕ} (pin : Fin d → Bool) (ib hb sb : Fin (other+1) → ℕ),
    let S := scaleData P lib mark geo pub regs advice free
    let G := wiringWith (machine P lib mark) P S d (link ξ (other+1) n) n e geo.fits
    Diagonal.signedContraction G.slot pin =
      ∑ ext, ∏ u, let rows := (G.processorFields u pin ext (ib u) (hb u) (sb u)).row
        nativeValue (scaleMachine (n := n) P lib (pub u) (regs u) rows) (ticks ξ teams n) (width n (1/2)) (n^25)

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicEndpointSemantics.lean
section

/-!
# Endpoint reads in the public rows of a sewn pack

The query index is the stable public cable number. The padded network stores the
corresponding edge at the inverse of the allocator's naming permutation. Both
endpoints of an unused row therefore read its reserved site, and its width is zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints

open Crossing Packing.Names ParseBatchSort
open scoped Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {S E k w : ℕ} (site : N.Site ↪ Fin S) (rows : N.Edge ↪ Fin E) (dummy : Fin E → N.Site)
variable {B : Type*}

/-- Padded layout endpoint addressed by a public row and a source/destination bit. -/
noncomputable def storedSite (i : Fin E) (source : Bool) : Fin S :=
  let L := Packing.Names.layout N rows dummy
  site (if source then L.src (rowSlot i) else L.dst (rowSlot i))

/-- Cable width read at a stable public name, including padding. -/
noncomputable def storedWidth (i : Fin E) : ℕ :=
  (Packing.Names.layout N rows dummy).width (rowSlot i)

/-- The actual live addresses and widths agree with the named padded network. -/
structure Represents (x : Inputs B S E k w → Bool) : Prop where
  /-- Both dynamic address words name the corresponding endpoints. -/
  addresses : ∀ i side, address x i side = (storedSite N site rows dummy i side).val
  /-- Width is read from its independent surviving cable column. -/
  widths : ∀ i, value (fun j => x (.inr (i,.inl j))) = storedWidth N rows dummy i

private theorem storedSite_occupied (e : N.Edge) (side : Bool) :
    storedSite N site rows dummy (rows e) side = site (if side then N.src e else N.dst e) := by
  cases side
  · exact congrArg site (dst_slot N rows dummy e)
  · exact congrArg site (src_slot N rows dummy e)

private theorem storedSite_unused (i : Fin E) (hi : i ∉ Set.range rows) (side : Bool) :
    storedSite N site rows dummy i side = site (dummy (rowSlot i)) := by
  cases side
  · exact congrArg site (unused_row N rows dummy i hi).2.1
  · exact congrArg site (unused_row N rows dummy i hi).1

/-- Row-wise field values suffice to present a complete padded cable table. This criterion
also applies to live circuit outputs that were produced by a previous shortening round. -/
theorem represents_of_rows {x : Inputs B S E k w → Bool}
    (occupied : ∀ e : N.Edge,
      (∀ side : Bool, address x (rows e) side = (site (if side then N.src e else N.dst e)).val) ∧
        value (fun j => x (.inr (rows e,.inl j))) = N.width e)
    (unused : ∀ i : Fin E, i ∉ Set.range rows →
      (∀ side, address x i side = (site (dummy (rowSlot i))).val) ∧
        value (fun j => x (.inr (i,.inl j))) = 0) :
    Represents N site rows dummy x := by
  constructor
  · intro i side
    by_cases hi : i ∈ Set.range rows
    · obtain ⟨e,rfl⟩ := hi
      exact ((occupied e).1 side).trans (congrArg Fin.val (storedSite_occupied N site rows dummy e side)).symm
    · exact ((unused i hi).1 side).trans (congrArg Fin.val (storedSite_unused N site rows dummy i hi side)).symm
  · intro i
    by_cases hi : i ∈ Set.range rows
    · obtain ⟨e,rfl⟩ := hi
      exact (occupied e).2.trans (width_slot N rows dummy e).symm
    · exact (unused i hi).2.trans (unused_row N rows dummy i hi).2.2.symm

/-- Canonical serialization of site data, stable endpoint IDs, and cable widths. -/
noncomputable def layoutInput (k w : ℕ) (data : Fin S → B → Bool) : Inputs B S E k w → Bool
  | .inl (s,b) => data s b
  | .inr (i,.inl j) => (storedWidth N rows dummy i).testBit (w-1-j.val)
  | .inr (i,.inr (side,j)) => (storedSite N site rows dummy i side).val.testBit (k-1-j.val)

/-- It suffices to bound the widths of occupied rows when serializing the padded network. -/
theorem represents_layoutInput (data : Fin S → B → Bool) (fit : S ≤ 2^k)
    (hwidth : ∀ e, N.width e < 2^w) :
    Represents N site rows dummy (layoutInput N site rows dummy k w data) := by
  constructor
  · intro i side
    exact (ParseRecords.bigValue_testBit k _).trans (Nat.mod_eq_of_lt ((storedSite N site rows dummy i side).isLt.trans_le fit))
  · intro i
    refine (ParseRecords.bigValue_testBit w _).trans (Nat.mod_eq_of_lt ?_)
    by_cases hi : i ∈ Set.range rows
    · obtain ⟨e,rfl⟩ := hi
      change (Packing.Names.layout N rows dummy).width (slot N rows e) < 2^w
      rw [width_slot]
      exact hwidth e
    · rw [storedWidth, (unused_row N rows dummy i hi).2.2]
      exact Nat.two_pow_pos _

variable [Fintype B]

/-- Both joined endpoint payloads and the forwarded width of one public cable. -/
def JoinedRow (fit : S ≤ 2^k) (x : Inputs B S E k w → Bool) (i : Fin E)
    (src dst : Fin S) (width : ℕ) : Prop :=
  let y := (join B w fit).eval x
  (∀ b, y (.inr ((i,true),b)) = x (.inl (src,b))) ∧
    (∀ b, y (.inr ((i,false),b)) = x (.inl (dst,b))) ∧
    value (fun j => y (.inl (.inr (i,.inl j)))) = width

variable {x : Inputs B S E k w → Bool}

/-- Bitwise reads in any legal public row, at its two actual padded endpoints. -/
theorem join_row (fit : S ≤ 2^k) (h : Represents N site rows dummy x) (i : Fin E) :
    JoinedRow fit x i (storedSite N site rows dummy i true) (storedSite N site rows dummy i false)
      (storedWidth N rows dummy i) := by
  refine ⟨fun b => join_bits fit x i true _ (h.addresses i true) b,
    fun b => join_bits fit x i false _ (h.addresses i false) b, ?_⟩
  simpa only [join_input] using h.widths i

/-- At the assigned public number both endpoints and the width are those of the original edge. -/
theorem join_occupied (fit : S ≤ 2^k) (h : Represents N site rows dummy x) (e : N.Edge) :
    JoinedRow fit x (rows e) (site (N.src e)) (site (N.dst e)) (N.width e) := by
  have result := join_row N site rows dummy fit h (rows e)
  rw [storedSite_occupied, storedSite_occupied] at result
  exact (width_slot N rows dummy e) ▸ result

/-- Substitute identified source, destination and width columns into the joined row. -/
theorem join_occupied_fields (fit : S ≤ 2^k) (h : Represents N site rows dummy x) (e : N.Edge)
    {src dst : N.Site} {width : ℕ} (hs : N.src e = src) (hd : N.dst e = dst) (hw : N.width e = width) :
    JoinedRow fit x (rows e) (site src) (site dst) width := by
  subst src dst width
  exact join_occupied N site rows dummy fit h e

/-- An unoccupied row reads its own reserved site at both ends and forwards width zero. -/
theorem join_unused (fit : S ≤ 2^k) (h : Represents N site rows dummy x) (i : Fin E)
    (hi : i ∉ Set.range rows) :
    JoinedRow fit x i (site (dummy (rowSlot i))) (site (dummy (rowSlot i))) 0 := by
  have result := join_row N site rows dummy fit h i
  rw [storedSite_unused N site rows dummy i hi, storedSite_unused N site rows dummy i hi] at result
  exact (unused_row N rows dummy i hi).2.2 ▸ result

end Shortening.PublicEndpoints

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep PublicEndpoints
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable {nSites nEdges nSeeds k w : ℕ} {B : Type*} [Fintype B]
variable (oldSite : p.layout.Site ↪ Fin nSites) (oldEdge : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)
variable (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)

variable (fit : siteCapacity e nSites nSeeds ≤ 2^k)
variable {x : Inputs B (siteCapacity e nSites nSeeds) (edgeCapacity e nEdges nSeeds) k w → Bool}
variable (h : Represents (output e p bin perm positive first q).layout
  (siteRows e p oldSite seed) (edgeRows e p bin perm oldEdge seed) dummy x)

include h

/-- A retained interval joins to the sites of its old cable and forwards the interval's own width. -/
theorem join_retained
    (c : {c : (layout p.layout bin perm m).Edge // c ∉ (partition p.layout bin perm m).selected}) :
    JoinedRow fit x (edgeRows e p bin perm oldEdge seed (.inr (.inl c)))
      (siteRows e p oldSite seed (.inl (p.layout.src c.val.1))) (siteRows e p oldSite seed (.inl (p.layout.dst c.val.1)))
      ((layout p.layout bin perm m).width c.val) :=
  join_occupied (output e p bin perm positive first q).layout _ _ dummy fit h (.inr (.inl c))

/-- A bank cable joins to its template sites within its own seed's site rectangle. -/
theorem join_bank (a : A) (u : TemplateEdge e) :
    JoinedRow fit x (edgeRows e p bin perm oldEdge seed (.inr (.inr ⟨a,u⟩)))
      (siteRows e p oldSite seed (.inr ⟨a,templateSrc e u⟩)) (siteRows e p oldSite seed (.inr ⟨a,templateDst e u⟩))
      (templateWidth e (blocks p.layout bin perm m a) (q a).val u) := by
  have field := bank_fields e p bin perm positive first q a u
  exact join_occupied_fields (output e p bin perm positive first q).layout _ _ dummy fit h (.inr (.inr ⟨a,u⟩))
    field.1 field.2.1 field.2.2

/-- A selected interval hook joins its old endpoint to the seed terminal with the correct direction
and crossing sign, while the forwarded width agrees with the descriptor's span. -/
theorem join_hook (binName : A → ℕ) (a : A) (d : Fin D)
    (c : {c : p.layout.Edge // bin c = some (perm d a)}) (source : Bool) :
    JoinedRow fit x (edgeRows e p bin perm oldEdge seed (seedHook e p bin perm a d c source))
      (siteRows e p oldSite seed (.inl (if source then p.layout.src c.val else p.layout.dst c.val)))
      (siteRows e p oldSite seed (.inr ⟨a,.inr (.inl (d, if source then positive c.val else !(positive c.val)))⟩))
      ((descriptor p.layout bin perm m binName c (some (d,true))).span) := by
  have field := hook_fields e p bin perm positive first q binName a d c source
  exact join_occupied_fields (output e p bin perm positive first q).layout _ _ dummy fit h (seedHook e p bin perm a d c source)
    field.1 field.2.1 field.2.2

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/ShortenPublicEndpointDense.lean
section

/-!
# Reading the sparse endpoint table in the densely numbered physical layout

Each physical cable queries the stable number of its original edge. Its dense
rank governs allocator order while the lookup table keeps the sparse public rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicEndpoints

open Crossing Packing.Names ParseBatchSort

variable {D S E k w : ℕ} {P B : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (site : N.Site ↪ Fin S) (rows : N.Edge ↪ Fin E) (dummy : Fin E → N.Site)

/-- Public sparse ID of each cable in the dense physical presentation. -/
noncomputable def densePublicRows : (denseLayout N rows).Edge ↪ Fin E :=
  (denseSlot N rows).symm.toEmbedding.trans rows

/-- Going through the dense layout preserves the original sparse query number. -/
theorem densePublicRows_slot (e : N.Edge) : densePublicRows N rows (denseSlot N rows e) = rows e :=
  congrArg rows ((denseSlot N rows).symm_apply_apply e)

/-- The occupied sparse public rows are exactly the same set after the dense relabeling. -/
theorem densePublicRows_range : Set.range (densePublicRows N rows) = Set.range rows := by
  ext i
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨(denseSlot N rows).symm v,rfl⟩
  · rintro ⟨v,rfl⟩
    exact ⟨denseSlot N rows v,densePublicRows_slot N rows v⟩

/-- The same physical input bits represent the dense layout with sparse queries, including
the inactive loops reserved at the same sites. This is the presentation used with
`Packing.Names.localRecords_denseLayout`. -/
theorem represents_denseLayout {x : Inputs B S E k w → Bool} (h : Represents N site rows dummy x) :
    Represents (denseLayout N rows) site (densePublicRows N rows) dummy x := by
  apply represents_of_rows
  · intro v
    obtain ⟨e,rfl⟩ := (denseSlot N rows).surjective v
    rw [densePublicRows_slot]
    have src : (denseLayout N rows).src (denseSlot N rows e) = N.src e := src_slot N _ _ e
    have dst : (denseLayout N rows).dst (denseSlot N rows e) = N.dst e := dst_slot N _ _ e
    have width : (denseLayout N rows).width (denseSlot N rows e) = N.width e := width_slot N _ _ e
    rw [src,dst,width]
    constructor
    · intro side
      cases side
      · exact (h.addresses (rows e) false).trans (congrArg (fun s => (site s).val) (dst_slot N rows dummy e))
      · exact (h.addresses (rows e) true).trans (congrArg (fun s => (site s).val) (src_slot N rows dummy e))
    · exact (h.widths (rows e)).trans (width_slot N rows dummy e)
  · intro i hi
    rw [densePublicRows_range] at hi
    have hole := unused_row N rows dummy i hi
    constructor
    · intro side
      cases side
      · exact (h.addresses i false).trans (congrArg (fun s => (site s).val) hole.2.1)
      · exact (h.addresses i true).trans (congrArg (fun s => (site s).val) hole.1)
    · exact (h.widths i).trans hole.2.2

end Shortening.PublicEndpoints

end BorderVNP
end Computability
end OAI

end
