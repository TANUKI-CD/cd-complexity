-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.DiagonalSignedIssuedReportBodies
import OAI.Computability.BorderVNP.DiagonalNativeInputAt
import OAI.Computability.BorderVNP.DiagonalSourceReportVisitWords
import OAI.Computability.BorderVNP.PackedNativeDemandCableCast
import OAI.Computability.BorderVNP.DiagonalSignedSharedCandidate
import OAI.Computability.BorderVNP.DiagonalIssuedSourceGeometry
import OAI.Computability.BorderVNP.DiagonalCalendarPlannerTask
import OAI.Computability.BorderVNP.DiagonalLocalPacketFinish
import OAI.Computability.BorderVNP.DiagonalCalendarLookupHostWords
import OAI.Computability.BorderVNP.DiagonalObservedDispatchReportRows
import OAI.Computability.BorderVNP.DiagonalRoutedHostAtPacket

set_option Elab.async true

-- OAI/Computability/BorderVNP/DiagonalEmittedReportTransport.lean
section

/-! # Relabelling the report issued on one actual argument prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder
open BorderVNP.Cube.Physical BorderVNP.Cube.TeamRowClock BorderVNP.Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacketGeometry CellDispatch Packing.BundleDirectory
open DiagonalTallyCellReports.ReportDirectory
open TeamContraction BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment FiniteEvaluator

variable {teams n w : ℕ} (a : SignedTaskArena.Layout)
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) (u : Fin (teams+1)) (p : (U u).Prefix a.id)
    (dir : Packing.Directory.Layout) (offsets ctl live ports : ℕ) (E I P A : Type)
    [Fintype P] [Fintype A] (wp wd B J : ℕ)

set_option quotPrecheck false
local_atom "vis" => PinStart.visits a.id U p
local_atom "orig" => (vis).reports.val.2.2
local_atom "fr" => FragmentRows.Layout.fromFrame ((U u).pub 0).val (readings orig)
local_atom "scan" => a.controlRows u.val ((U u).pub 0).val offsets ctl live ports
local_atom "stages" =>
  (argumentVisitsEquiv (U u).pub (CompactMachine.install SparseExterior.driver n (U u).routines)
    (vis).reports.val.2.1 orig).symm (vis).arguments

/-- The report issuer's actual emitter and its dependent operands, including the
original report seed and the roster returned at that emitter's argument cut. -/
structure EmittedReport where
  /-- The returned memory fits the fragment layout decoded from its own controls. -/
  fit : (fr).Fits w (readings orig)
  /-- The decoded layout has exactly the cells reserved by the signed arena. -/
  cells : a.fragments.cells=(fr).cells
  /-- The actual emitter and bucket program on the returned reports. -/
  emission : SparseEmission a fr orig fit cells
  /-- Physical bit function read to build the sparse cell rows. -/
  data : ℕ → ℕ → Bool
  /-- The placed cells and packet bodies installed by this emitter. -/
  patch : SparsePatch (w:=w) (Fin dir.entries) scan (readings emission.output)
  /-- Original cell inputs in the native compressed order. -/
  row : (i : Fin ((scan).toLayout.before (readings emission.output) a.cube.cells)) →
    SparseCell a fr orig data i.val
  /-- Lengths of the rows in the original public declaration. -/
  declaration : LengthDeclaration a.cube.n a.cube.header.d
  /-- The group labels of the original physical cells. -/
  label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d
  /-- Receiving cell for each physical incidence. -/
  recv : A → Fin a.cube.cells
  /-- Width of each incoming incidence. -/
  incoming : A → ℕ
  /-- Layout in which the original reports were formed. -/
  layout : ReportLayout
  /-- The receiving cell of each input bundle. -/
  home : Fin J → Fin a.cube.cells
  /-- The original bundles in source order. -/
  payload : Fin J → ReportBundle
  /-- The external bits counted at each source cell. -/
  external : ℕ → ℕ
  /-- The supplied bits counted at each source cell. -/
  supply : ℕ → ℕ
  /-- Width of the private argument at each source cell. -/
  privateWidth : ℕ → ℕ
  /-- Scalar report bits indexed by their original positions. -/
  digits : ℕ → Fin layout.gadgets → Fin layout.countWidth → Bool
  /-- The cursor used to open the original report tape. -/
  cursor : ReportCursor
  /-- The tape seed on the exact owned cell list scanned by the emitter. -/
  seed : PreparedReportInput (U u).pub (vis).controls.val.2.2
    (sourceCells layout home payload u.val ((scan).owner (readings emission.output)) external supply privateWidth digits)
    cursor dir.description
  /-- The input returned by the native sparse argument builder. -/
  launch : SparseEmission.NativeInputAt (team:=u.val) (frame:=((U u).pub 0).val) (offsets:=offsets) (ctl:=ctl)
    (live:=live) (ports:=ports) a.id U p emission patch row dir.description
  /-- The physical report assembled for that same input. -/
  issued : SparseEmission.IssuedReportData (E:=E) (I:=I) (P:=P) (wp:=wp) (wd:=wd) (copies:=a.cube.teams)
    (H:=a.p.parameters) (B:=B) a a.id U p emission dir patch row declaration label recv incoming
    layout home payload external supply privateWidth digits seed
  /-- Issuer and argument builder observed exactly the same native source. -/
  native_eq : issued.native=launch.native
  /-- The bucket registers equal the registers at the actual returned stage. -/
  bank_eq : emission.bank=(stages).1.val.2.1
  /-- The bucket RAM equals the RAM at the actual returned stage. -/
  output_eq : emission.output=(stages).1.val.2.2

variable {a U u p dir offsets ctl live ports E I P A wp wd B J}
local notation3 (prettyPrint := false) "rowAt(" task "," run ")" =>
  EmittedReport task U u run dir offsets ctl live ports E I P A wp wd B J

/-- The argument window uses the word array produced by this report's emitter. -/
abbrev EmittedReport.Window (d : rowAt(a,p)) (X budget : ℕ) :=
  PinStart.PublishedArgumentWindow a a.id U p d.declaration d.label d.recv d.incoming X dir.description
    wp wd a.cube.teams a.p.parameters B fr scan (readings d.emission.output) budget

/-- Relabel every operand together at an equal layout on the same recorded prefix. -/
def EmittedReport.reindex (d : rowAt(a,p)) {b : SignedTaskArena.Layout} (layoutEq : a=b)
    (q : (U u).Prefix b.id) (same : HEq p q) : rowAt(b,q) := by
  subst b
  obtain rfl := eq_of_heq same
  exact d

/-- Any further dependent observation on the report, including the published window
with its specified profile and assignment, travels with the same emitter. -/
def EmittedReport.reindexWith (d : rowAt(a,p))
    (Q : (b : SignedTaskArena.Layout) → (q : (U u).Prefix b.id) → rowAt(b,q) → Sort*)
    {b : SignedTaskArena.Layout} (layoutEq : a=b) (q : (U u).Prefix b.id) (same : HEq p q)
    (observed : Q a p d) : Q b q (d.reindex layoutEq q same) := by
  subst b
  obtain rfl := eq_of_heq same
  exact observed

/-- The report's original seed, launch, issued data and roster all have their
original values after relabelling. The untyped RAM outputs are literally equal. -/
theorem EmittedReport.reindex_observations (d : rowAt(a,p)) {b : SignedTaskArena.Layout} (layoutEq : a=b)
    (q : (U u).Prefix b.id) (same : HEq p q) :
    let d' := d.reindex layoutEq q same
    d'.emission.output=d.emission.output ∧ d'.emission.bank=d.emission.bank ∧
      d'.layout=d.layout ∧ d'.payload=d.payload ∧ HEq d'.seed d.seed ∧
      HEq d'.launch d.launch ∧ HEq d'.issued d.issued ∧ HEq d'.issued.roster d.issued.roster := by
  subst b
  obtain rfl := eq_of_heq same
  exact ⟨rfl,rfl,rfl,rfl,HEq.rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩

section Publication

variable (dir : Packing.Directory.Layout) (origin : ℕ)
local notation3 (prettyPrint := false) "offsetAt(" c ")" =>
  (Packing.RoutingOutputs.bases origin (c : SignedTaskArena.Layout × ℕ × ℕ).2.2 c.2.1 dir.entries).ends
local notation3 (prettyPrint := false) "controlAt(" c ")" =>
  Packing.RoutingOutputs.controlsBase origin (c : SignedTaskArena.Layout × ℕ × ℕ).2.2 c.2.1 dir.entries ports
local notation3 (prettyPrint := false) "liveAt(" c ")" =>
  (Packing.RoutingOutputs.bases origin (c : SignedTaskArena.Layout × ℕ × ℕ).2.2 c.2.1 dir.entries).livePairs
local notation3 (prettyPrint := false) "publishedRow(" c "," run ")" =>
  EmittedReport (c : SignedTaskArena.Layout × ℕ × ℕ).1 U u run dir offsetAt(c) controlAt(c) liveAt(c)
    ports E I P A wp wd B J

/-- Relabel the task and the physical rectangle used for the three row
addresses together, preserving any observation on the original report. -/
def EmittedReport.reindexPublication {before after : SignedTaskArena.Layout × ℕ × ℕ}
    {source : (U u).Prefix before.1.id} (d : publishedRow(before,source))
    (Q : (c : SignedTaskArena.Layout × ℕ × ℕ) → (q : (U u).Prefix c.1.id) → publishedRow(c,q) → Sort*)
    (eq : before=after) (q : (U u).Prefix after.1.id) (same : HEq source q)
    (observed : Q before source d) : (report : publishedRow(after,q)) ×' Q after q report := by
  subst after
  obtain rfl := eq_of_heq same
  exact ⟨d,observed⟩

/-- Even when the report addresses are rewritten with the network rectangle,
the emitter, issued source, native roster and its attached witness are precisely
the ones originally returned on this prefix. -/
theorem EmittedReport.reindexPublication_preserves {before after : SignedTaskArena.Layout × ℕ × ℕ}
    {source : (U u).Prefix before.1.id} (d : publishedRow(before,source))
    (Q : (c : SignedTaskArena.Layout × ℕ × ℕ) → (q : (U u).Prefix c.1.id) → publishedRow(c,q) → Sort*)
    (eq : before=after) (q : (U u).Prefix after.1.id) (same : HEq source q)
    (observed : Q before source d) :
    let moved := d.reindexPublication dir origin Q eq q same observed
    moved.1.emission.output=d.emission.output ∧ moved.1.emission.bank=d.emission.bank ∧
      HEq moved.1.seed d.seed ∧ HEq moved.1.launch d.launch ∧ HEq moved.1.issued.roster d.issued.roster ∧
      HEq moved.2 observed := by
  subst after
  obtain rfl := eq_of_heq same
  exact ⟨rfl,rfl,HEq.rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩

end Publication

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalIssuedWindowTransport.lean
section

/-! # The charged window on the very same relabelled emitter return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Evaluator VPVNP.BurstRAM BorderVNP.Cube Physical

/-- The original public-directory return and assignment still certify the
window on the jointly relabelled emitter, seed, native launch and report data.
Both observations are retained on that report's emitted words. -/
theorem EmittedReport.reindex_issued_window
    {teams n w X budget offsets ctl live ports wp wd B J : ℕ}
    {a b : SignedTaskArena.Layout} {U : Fin (teams+1) → PinStart SparseExterior.driver n w}
    {u : Fin (teams+1)} {p : (U u).Prefix a.id} {q : (U u).Prefix b.id} {dir : Packing.Directory.Layout}
    {E I P A Z : Type} [Fintype P] [Fintype A] (d : EmittedReport a U u p dir offsets ctl live ports E I P A wp wd B J)
    (layout : a=b) (same : HEq p q) (profile : Z → ℕ → ℕ) (observed : Z → (ℕ → ℕ) → Prop)
    (source : ∃ z assigned, observed z assigned ∧ ∃ win : d.Window X budget,
      win.profile=profile z ∧ win.assigned=assigned) :
    ∃ z assigned, observed z assigned ∧ ∃ win : (d.reindex layout q same).Window X budget,
      win.profile=profile z ∧ win.assigned=assigned := by
  obtain ⟨z,assigned,ran,win,auth⟩ := source
  let next := d.reindexWith (fun _ _ report =>
    {payment : report.Window X budget // payment.profile=profile z ∧ payment.assigned=assigned})
    layout q same ⟨win,auth⟩
  exact ⟨z,assigned,ran,next.val,next.property⟩

/-- Attach a registered window at the construction of the real report. The
declaration and three native packet arrays are those used in its issued data,
and the relabelled window refers to its very same emitted RAM. -/
theorem EmittedReport.reindex_issued_packet
    {teams n w X budget offsets ctl live ports wp wd B J : ℕ}
    {a b : SignedTaskArena.Layout} {U : Fin (teams+1) → PinStart SparseExterior.driver n w}
    {u : Fin (teams+1)} {p : (U u).Prefix a.id} {q : (U u).Prefix b.id} {dir : Packing.Directory.Layout}
    {E I P A Z : Type} [Fintype P] [Fintype A] (d : EmittedReport a U u p dir offsets ctl live ports E I P A wp wd B J)
    (layout : a=b) (same : HEq p q) {decl : LengthDeclaration a.cube.n a.cube.header.d}
    {label : Fin a.cube.cells → Cube.Label (a.cube.n+1) a.cube.header.d} {recv : A → Fin a.cube.cells} {incoming : A → ℕ}
    (coordinates : (d.declaration,d.label,d.recv,d.incoming)=(decl,label,recv,incoming))
    (profile : Z → ℕ → ℕ) (observed : Z → (ℕ → ℕ) → Prop)
    (source : ∃ z assigned, observed z assigned ∧ ∃ win :
      PinStart.PublishedArgumentWindow a a.id U p decl label recv incoming X dir.description wp wd a.cube.teams a.p.parameters B
        (FragmentRows.Layout.fromFrame ((U u).pub 0).val (readings (PinStart.visits a.id U p).reports.val.2.2))
        (a.controlRows u.val ((U u).pub 0).val offsets ctl live ports) (readings d.emission.output) budget,
        win.profile=profile z ∧ win.assigned=assigned) :
    ∃ z assigned, observed z assigned ∧
      (∃ win : d.Window X budget, win.profile=profile z ∧ win.assigned=assigned) ∧
      ∃ win : (d.reindex layout q same).Window X budget, win.profile=profile z ∧ win.assigned=assigned := by
  obtain ⟨declAt,rest⟩ := Prod.mk.inj coordinates
  obtain ⟨labelAt,rest⟩ := Prod.mk.inj rest
  obtain ⟨recvAt,widthAt⟩ := Prod.mk.inj rest
  subst decl
  subst label
  subst recv
  subst incoming
  obtain ⟨z,assigned,runs,win,auth⟩ := source
  let next := d.reindexWith (fun _ _ report =>
    {payment : report.Window X budget // payment.profile=profile z ∧ payment.assigned=assigned})
    layout q same ⟨win,auth⟩
  exact ⟨z,assigned,runs,⟨win,auth⟩,next.val,next.property⟩

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPairedIssuedWindow.lean
section

/-! # The original schedule and the window on its jointly deployed report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Evaluator VPVNP.BurstRAM BorderVNP.Cube Physical

variable {teams n w offsets ctl live ports wp wd B J os' ctl' live' ports' : ℕ}
    {a b : SignedTaskArena.Layout} {U : Fin (teams+1) → PinStart SparseExterior.driver n w}
    {u : Fin (teams+1)} {p : (U u).Prefix a.id} {q : (U u).Prefix b.id} {dir : Packing.Directory.Layout}
    {E I P A : Type} [Fintype P] [Fintype A]

local_atom "old" => EmittedReport a U u p dir offsets ctl live ports E I P A wp wd B J
local_atom "new" => EmittedReport b U u q dir os' ctl' live' ports' E I P A wp wd B J

/-- The emitter, patched bank, issued rows and the full native issue record
belong to the initial report, including their dependent indices. -/
structure EmittedReport.OriginalPackets (d : old) (placed : new) : Prop where
  emission : HEq placed.emission d.emission
  patch : HEq placed.patch d.patch
  rows : HEq placed.row d.row
  issued : HEq placed.issued d.issued

/-- Both allocations use the original report return and the same replayed
directory assignment. The executable operands remain those of the original
report through the change of layout and of the three public addresses. -/
def EmittedReport.WindowPair (d : old) (placed : new) (X budget : ℕ) {Z : Type}
    (profile : Z → ℕ → ℕ) (observed : Z → (ℕ → ℕ) → Prop) : Prop :=
  placed.emission.output=d.emission.output ∧ placed.emission.bank=d.emission.bank ∧
  HEq placed.seed d.seed ∧ HEq placed.launch d.launch ∧ HEq placed.issued.roster d.issued.roster ∧
  ∃ z assigned, observed z assigned ∧
    (∃ win : d.Window X budget, win.profile=profile z ∧ win.assigned=assigned) ∧
    ∃ win : placed.Window X budget, win.profile=profile z ∧ win.assigned=assigned ∧ d.OriginalPackets placed

/-- The original report's argument return fits the selected budget. -/
theorem EmittedReport.WindowPair.plannerWindow {d : old} {placed : new} {X budget : ℕ} {Z : Type}
    {profile : Z → ℕ → ℕ} {observed : Z → (ℕ → ℕ) → Prop}
    (pair : d.WindowPair placed X budget profile observed) : Nonempty (d.Window X budget) := by
  obtain ⟨_,_,_,⟨win,_⟩,_⟩ := pair.2.2.2.2.2
  exact ⟨win⟩

/-- The jointly deployed report has the same charged argument window. -/
theorem EmittedReport.WindowPair.deployedWindow {d : old} {placed : new} {X budget : ℕ} {Z : Type}
    {profile : Z → ℕ → ℕ} {observed : Z → (ℕ → ℕ) → Prop}
    (pair : d.WindowPair placed X budget profile observed) : Nonempty (placed.Window X budget) := by
  obtain ⟨_,_,_,_,win,_⟩ := pair.2.2.2.2.2
  exact ⟨win⟩

/-- The window pair retains the complete named emitter and report inputs. -/
theorem EmittedReport.WindowPair.originalPackets {d : old} {placed : new} {X budget : ℕ} {Z : Type}
    {profile : Z → ℕ → ℕ} {observed : Z → (ℕ → ℕ) → Prop}
    (pair : d.WindowPair placed X budget profile observed) : d.OriginalPackets placed := by
  obtain ⟨_,_,_,_,_,_,_,same⟩ := pair.2.2.2.2.2
  exact same

/-- The charged directory and its observations on a particular emitted bank. -/
def EmittedReport.CandidateWindow (d : old) (X budget : ℕ) {Z : Type}
    (decl : LengthDeclaration a.cube.n a.cube.header.d)
    (label : Fin a.cube.cells → Cube.Label (a.cube.n+1) a.cube.header.d)
    (recv : A → Fin a.cube.cells) (incoming : A → ℕ)
    (profile : Z → ℕ → ℕ) (observed : Z → (ℕ → ℕ) → Prop) : Prop :=
  ∃ z assigned, observed z assigned ∧ ∃ win :
      PinStart.PublishedArgumentWindow a a.id U p decl label recv incoming X dir.description wp wd a.cube.teams a.p.parameters B
        (FragmentRows.Layout.fromFrame ((U u).pub 0).val (readings (PinStart.visits a.id U p).reports.val.2.2))
        (a.controlRows u.val ((U u).pub 0).val offsets ctl live ports) (readings d.emission.output) budget,
        win.profile=profile z ∧ win.assigned=assigned

/-- Supply the registered native charge to the genuine joint report transport,
after identifying the four coordinate fields of the funded source packet. -/
theorem EmittedReport.deploy_issued_packet (d : old) {X budget : ℕ} {Z : Type}
    {decl : LengthDeclaration a.cube.n a.cube.header.d}
    {label : Fin a.cube.cells → Cube.Label (a.cube.n+1) a.cube.header.d} {recv : A → Fin a.cube.cells} {incoming : A → ℕ}
    (coordinates : (d.declaration,d.label,d.recv,d.incoming)=(decl,label,recv,incoming))
    (profile : Z → ℕ → ℕ) (observed : Z → (ℕ → ℕ) → Prop)
    (source : d.CandidateWindow X budget decl label recv incoming profile observed)
    (move : ∀ {T : Type} (header : T → ℕ → ℕ) (returned : T → (ℕ → ℕ) → Prop),
      d.WindowPair d X budget header returned → (placed : new) ×' d.WindowPair placed X budget header returned) :
    Nonempty ((placed : new) ×' d.WindowPair placed X budget profile observed) := by
  obtain ⟨z,assigned,ran,paid,_⟩ := d.reindex_issued_packet (q:=p) rfl HEq.rfl coordinates profile observed source
  obtain ⟨win,headerAt,assignedAt⟩ := paid
  exact ⟨move profile observed ⟨rfl,rfl,HEq.rfl,HEq.rfl,HEq.rfl,z,assigned,ran,⟨win,headerAt,assignedAt⟩,
    win,headerAt,assignedAt,HEq.rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩⟩

section Rectangle

variable (dir : Packing.Directory.Layout) (base : ℕ) {before after : SignedTaskArena.Layout × ℕ × ℕ}
local notation3 (prettyPrint := false) "table(" c ")" => Packing.RoutingOutputs.bases base c.2.2 c.2.1 dir.entries
local notation3 (prettyPrint := false) "ctrl(" c ")" =>
  Packing.RoutingOutputs.controlsBase base c.2.2 c.2.1 dir.entries ports
local notation3 (prettyPrint := false) "row(" c "," run ")" =>
  EmittedReport c.1 U u run dir (table(c)).ends ctrl(c) (table(c)).livePairs ports E I P A wp wd B J

/-- Deploy the authentic issued window with the true report when both the task
and the physical rectangle feeding its addresses are relabelled. -/
theorem EmittedReport.deploy_issued_rectangle {p₀ : (U u).Prefix before.1.id} {p₁ : (U u).Prefix after.1.id}
    (d : row(before,p₀)) (rect : before=after) (samePrefix : HEq p₀ p₁)
    {X budget : ℕ} {Z : Type} {decl : LengthDeclaration before.1.cube.n before.1.cube.header.d}
    {label : Fin before.1.cube.cells → Cube.Label (before.1.cube.n+1) before.1.cube.header.d}
    {recv : A → Fin before.1.cube.cells} {incoming : A → ℕ}
    (coords : (d.declaration,d.label,d.recv,d.incoming)=(decl,label,recv,incoming))
    (profile : Z → ℕ → ℕ) (observed : Z → (ℕ → ℕ) → Prop)
    (charged : d.CandidateWindow X budget decl label recv incoming profile observed) :
    Nonempty ((placed : row(after,p₁)) ×' d.WindowPair placed X budget profile observed) :=
  d.deploy_issued_packet coords profile observed charged (fun headerAt returned starting =>
    EmittedReport.reindexPublication (before:=before) (after:=after) dir base d
      (fun _ _ report => d.WindowPair report X budget headerAt returned) rect p₁ samePrefix starting)

end Rectangle

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalEmittedNativeWindow.lean
section

/-! # The paid window on the original emitted report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Evaluator VPVNP.BurstRAM BorderVNP.Cube Physical

variable {teams n w offsets ctl live ports wp wd B J X budget charge : ℕ}
    {a : SignedTaskArena.Layout} {U : Fin (teams+1) → PinStart SparseExterior.driver n w}
    {u : Fin (teams+1)} {p : (U u).Prefix a.id} {dir : Packing.Directory.Layout}
    {E I P A : Type} [Fintype P] [Fintype A]

/-- A window measured on the candidate's actual output gives the original
report's window at the issuer's rate. The four coordinates identify the same
declaration, cell labels, receiving cells and incoming widths. -/
def EmittedReport.windowFromNative
    (d : EmittedReport a U u p dir offsets ctl live ports E I P A wp wd B J)
    {decl : LengthDeclaration a.cube.n a.cube.header.d}
    {label : Fin a.cube.cells → Cube.Label (a.cube.n+1) a.cube.header.d}
    {recv : A → Fin a.cube.cells} {incoming : A → ℕ}
    (coordinates : (d.declaration,d.label,d.recv,d.incoming)=(decl,label,recv,incoming))
    (rate : budget=charge)
    (window : PinStart.PublishedArgumentWindow a a.id U p decl label recv incoming X dir.description wp wd
      a.cube.teams a.p.parameters B
      (FragmentRows.Layout.fromFrame ((U u).pub 0).val (readings (PinStart.visits a.id U p).reports.val.2.2))
      (a.controlRows u.val ((U u).pub 0).val offsets ctl live ports) (readings d.emission.output) budget) :
    d.Window X charge := by
  obtain ⟨declAt,rest⟩ := Prod.mk.inj coordinates
  obtain ⟨labelAt,rest⟩ := Prod.mk.inj rest
  obtain ⟨recvAt,widthAt⟩ := Prod.mk.inj rest
  subst decl label recv incoming charge
  exact window

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFundedReportAddresses.lean
section

/-! # Relabelling the addresses of an already funded original report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder
open BorderVNP.Cube.Physical BorderVNP.Cube.TeamRowClock BorderVNP.Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacketGeometry CellDispatch Packing.BundleDirectory
open DiagonalTallyCellReports.ReportDirectory
open TeamContraction BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment FiniteEvaluator
open CompactMachine CellMacro.Generator

set_option quotPrecheck false
local notation3 (prettyPrint := false) "visit(" a "," U "," p ")" => PinStart.visits (a : SignedTaskArena.Layout).id U p
local notation3 (prettyPrint := false) "memory(" a "," U "," p ")" => (visit(a,U,p)).reports.val.2.2
local notation3 (prettyPrint := false) "fragment(" a "," U "," u "," p ")" =>
  FragmentRows.Layout.fromFrame (((U) (u)).pub 0).val (readings memory(a,U,p))

variable {teams n w : ℕ} {a : SignedTaskArena.Layout}
    {U : Fin (teams+1) → PinStart SparseExterior.driver n w} {u : Fin (teams+1)} {p : (U u).Prefix a.id}
    {dir : Packing.Directory.Layout} {offsets ctl live ports : ℕ} {E I P A : Type}
    [Fintype P] [Fintype A] {wp wd B J : ℕ}

/-- The original source facts in the funded report constructor. The emitted
RAM, original seed, issued call and saved placement use the same witness. -/
abbrev EmittedReport.FundedFacts (d : EmittedReport a U u p dir offsets ctl live ports E I P A wp wd B J)
    {fit : (fragment(a,U,u,p)).Fits w (readings memory(a,U,p))}
    {cells : a.fragments.cells=(fragment(a,U,u,p)).cells}
    (emission : SparseEmission a (fragment(a,U,u,p)) (memory(a,U,p)) fit cells)
    (decl : LengthDeclaration a.cube.n a.cube.header.d) (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d)
    (recv : A → Fin a.cube.cells) (incoming : A → ℕ) (home : Fin J → Fin a.cube.cells)
    (layout : ReportLayout) (payload : Fin J → ReportBundle) {Seed : Prop} (seed : Seed)
    (native : PinStart.SparseSource a.id U p) (owner : ℕ → ℕ) {Index : Type*} (index : Index → ℕ)
    (want : Index → CellInput) {tags rows : ℕ} (directory : SiteWords.Directory (Fin tags) (Fin dir.entries) (rows+1)) :=
  d.declaration=decl ∧ d.label=label ∧ d.recv=recv ∧ d.incoming=incoming ∧
    d.emission=emission ∧ d.home=home ∧ d.layout=layout ∧ d.payload=payload ∧ HEq d.seed seed ∧
    d.launch.native=native ∧ OwnerTable (U u).pub p.2.val.2.2 ⟨u.val,a.before.limit,a.cube.cells⟩ owner ∧
    (∀ i,d.launch.native.logicalAt (index i)=want i) ∧ Nonempty (SavedSparsePlacement directory d.launch.native.logicalAt)

local notation3 (prettyPrint := false) "report(" idx ")" =>
  EmittedReport a U u p dir (idx : ℕ × ℕ × ℕ).1 idx.2.1 idx.2.2 ports E I P A wp wd B J

/-- The original report and any dependent observation of it survive equal
offset, control, and live table addresses on the same task and prefix. -/
def EmittedReport.reindexExactAddressesWith {before after : ℕ × ℕ × ℕ} (same : before=after)
    (Q : (k : ℕ × ℕ × ℕ) → report(k) → Sort*) (d : report(before)) (receipt : Q before d) :
    (moved : report(after)) ×' Q after moved := by
  subst after
  exact ⟨d,receipt⟩

/-- In particular the moved emitter and its seed, launch, patch, issued
roster and the accompanying receipt are the ones in the original return. -/
theorem EmittedReport.reindexExactAddressesWith_keeps {before after : ℕ × ℕ × ℕ} (same : before=after)
    (Q : (k : ℕ × ℕ × ℕ) → report(k) → Sort*) (d : report(before)) (receipt : Q before d) :
    let moved := d.reindexExactAddressesWith same Q receipt
    moved.1.emission=d.emission ∧ HEq moved.1.seed d.seed ∧ HEq moved.1.patch d.patch ∧
      HEq moved.1.launch d.launch ∧ HEq moved.1.issued.roster d.issued.roster ∧ HEq moved.2 receipt := by
  subst after
  exact ⟨rfl,HEq.rfl,HEq.rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩

/-- Move the complete result of the funded issuer to its equal reader
addresses, with each original source read and geometric assignment intact. -/
def EmittedReport.atReportAddresses (a : SignedTaskArena.Layout) (dir : Packing.Directory.Layout)
    (before after : ℕ × ℕ × ℕ) (ports : ℕ) (same : before=after)
    {teams n w : ℕ} {U : Fin (teams+1) → PinStart SparseExterior.driver n w} {u : Fin (teams+1)}
    {p : (U u).Prefix a.id} {E I P A : Type} [Fintype P] [Fintype A] {wp wd B J : ℕ}
    {fit : (fragment(a,U,u,p)).Fits w (readings memory(a,U,p))}
    {cells : a.fragments.cells=(fragment(a,U,u,p)).cells}
    {emission : SparseEmission a (fragment(a,U,u,p)) (memory(a,U,p)) fit cells}
    {decl : LengthDeclaration a.cube.n a.cube.header.d} {label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d}
    {recv : A → Fin a.cube.cells} {incoming : A → ℕ} {home : Fin J → Fin a.cube.cells}
    {layout : ReportLayout} {payload : Fin J → ReportBundle} {Seed : Prop} {seed : Seed}
    {native : PinStart.SparseSource a.id U p} {owner : ℕ → ℕ} {Index : Type*} {index : Index → ℕ}
    {want : Index → CellInput} {tags rows : ℕ} {directory : SiteWords.Directory (Fin tags) (Fin dir.entries) (rows+1)}
    (source : {d : EmittedReport a U u p dir before.1 before.2.1 before.2.2 ports E I P A wp wd B J // d.FundedFacts emission decl label recv incoming home layout payload seed
      native owner index want directory}) :
    {d : EmittedReport a U u p dir after.1 after.2.1 after.2.2 ports E I P A wp wd B J // d.FundedFacts emission decl label recv incoming home layout payload seed
      native owner index want directory} := by
  subst after
  exact source

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalStoredOriginalFieldFacts.lean
section

/-! # Coordinates, layout and payload of an original funded report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder
open BorderVNP.Cube.Physical BorderVNP.Cube.TeamRowClock BorderVNP.Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacketGeometry CellDispatch Packing.BundleDirectory
open DiagonalTallyCellReports.ReportDirectory
open TeamContraction BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment FiniteEvaluator
open CompactMachine CellMacro.Generator

set_option quotPrecheck false
local notation3 (prettyPrint := false) "visit(" a "," U "," p ")" => PinStart.visits (a : SignedTaskArena.Layout).id U p
local notation3 (prettyPrint := false) "memory(" a "," U "," p ")" => (visit(a,U,p)).reports.val.2.2
local notation3 (prettyPrint := false) "fragment(" a "," U "," u "," p ")" =>
  FragmentRows.Layout.fromFrame (((U) (u)).pub 0).val (readings memory(a,U,p))

variable {teams n w : ℕ} {a : SignedTaskArena.Layout}
    {U : Fin (teams + 1) → PinStart SparseExterior.driver n w} {u : Fin (teams + 1)} {p : (U u).Prefix a.id}
    {dir : Packing.Directory.Layout} {offsets ctl live ports : ℕ} {E I P A : Type}
    [Fintype P] [Fintype A] {wp wd B J : ℕ}

local_atom "report" => EmittedReport a U u p dir offsets ctl live ports E I P A wp wd B J

/-- The original funding receipt supplies the report coordinates, its layout in the chart,
and the saved payload used to bound its marks. -/
theorem EmittedReport.payStoredOriginalFields
    (decl : LengthDeclaration a.cube.n a.cube.header.d)
    (label : Fin a.cube.cells → Label (a.cube.n + 1) a.cube.header.d) (recv : A → Fin a.cube.cells)
    (incoming : A → ℕ) (home : Fin J → Fin a.cube.cells) (layout chart : ReportLayout) (payload : Fin J → ReportBundle)
    (coordinates marks : report → Prop)
    (paysCoordinates : ∀ d : report, d.declaration = decl → d.label = label →
      d.recv = recv → d.incoming = incoming → coordinates d)
    (paysMarks : ∀ d : report, d.payload = payload → marks d)
    (atChart : layout = chart)
    {fit : (fragment(a,U,u,p)).Fits w (readings memory(a,U,p))}
    {cells : a.fragments.cells = (fragment(a,U,u,p)).cells}
    (emission : SparseEmission a (fragment(a,U,u,p)) (memory(a,U,p)) fit cells)
    {Seed : Prop} (seed : Seed)
    (native : PinStart.SparseSource a.id U p) (owner : ℕ → ℕ) {Index : Type*} (index : Index → ℕ)
    (want : Index → CellInput) {tags rows : ℕ} (directory : SiteWords.Directory (Fin tags) (Fin dir.entries) (rows + 1))
    (original : {d : report // d.FundedFacts emission decl label recv incoming home layout payload
      seed native owner index want directory})
    : coordinates original.val ∧ original.val.layout = chart ∧ marks original.val := by
  obtain ⟨hDecl, hLabel, hRecv, hIncoming, _, _, hLayout, hPayload, _⟩ := original.property
  exact ⟨paysCoordinates original.val hDecl hLabel hRecv hIncoming,
    hLayout.trans atChart, paysMarks original.val hPayload⟩

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFundedOriginalDemandRows.lean
section

/-! # The same funded report on the original demand row indices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder
open BorderVNP.Cube.Physical BorderVNP.Cube.TeamRowClock BorderVNP.Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacketGeometry CellDispatch Packing.BundleDirectory
open DiagonalTallyCellReports.ReportDirectory
open TeamContraction BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment FiniteEvaluator
open CompactMachine CellMacro.Generator

set_option quotPrecheck false
local notation3 (prettyPrint := false) "visit(" a "," U "," p ")" => PinStart.visits (a : SignedTaskArena.Layout).id U p
local notation3 (prettyPrint := false) "memory(" a "," U "," p ")" => (visit(a,U,p)).reports.val.2.2
local notation3 (prettyPrint := false) "fragment(" a "," U "," u "," p ")" =>
  FragmentRows.Layout.fromFrame (((U) (u)).pub 0).val (readings memory(a,U,p))

open Packing.RoutingOutputs

private theorem rowFibre_eq {C : ℕ} {before after : List Packing.Directory.Row}
    (same : before=after) {src : Fin before.length → Fin C} {dst : Fin after.length → Fin C}
    (sameReceiver : HEq src dst)
    (Family : (rows : List Packing.Directory.Row) → (Fin rows.length → Fin C) → Type*) :
    Family before src=Family after dst := by
  subst after
  obtain rfl := eq_of_heq sameReceiver
  rfl

/-- Removing the cable-count cast in the original seven-word demand table
reindexes its receiver and width together. The funded report, its native
source and saved placement all come from the same physical input. -/
noncomputable def EmittedReport.atOriginalDemandRows (a : SignedTaskArena.Layout) {dim edgeCount physicalCount portCount : ℕ}
    {Port : Type} [Fintype Port] {width : Port → ℕ} (network : Network dim Port width)
    (cell : network.Site → Fin a.cube.cells) (edge : network.Edge ↪ Fin edgeCount)
    (bound : edgeCount=physicalCount) (port : Port ↪ Fin portCount) (dir : Packing.Directory.Layout)
    (original : Fin dir.entries ↪ network.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ Port) (gap : ℕ)
    {teams n w : ℕ} {U : Fin (teams+1) → PinStart SparseExterior.driver n w} {u : Fin (teams+1)}
    {p : (U u).Prefix a.id} {E I P : Type} [Fintype P] {wp wd B J offsets ctl start ports : ℕ}
    {fit : (fragment(a,U,u,p)).Fits w (readings memory(a,U,p))}
    {cells : a.fragments.cells=(fragment(a,U,u,p)).cells}
    {emission : SparseEmission a (fragment(a,U,u,p)) (memory(a,U,p)) fit cells}
    {decl : LengthDeclaration a.cube.n a.cube.header.d} {label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d}
     {home : Fin J → Fin a.cube.cells}
    {layout : ReportLayout} {payload : Fin J → ReportBundle} {Seed : Prop} {seed : Seed}
    {native : PinStart.SparseSource a.id U p} {owner : ℕ → ℕ} {Index : Type*} {index : Index → ℕ}
    {want : Index → CellInput} {tags rows : ℕ} {directory : SiteWords.Directory (Fin tags) (Fin dir.entries) (rows+1)}
    {destination : dir.DestinationBounds} :
  let padded := edge.trans (finCongr bound).toEmbedding
  let reportAt (rs : List Packing.Directory.Row) (receiver : Fin rs.length → Fin a.cube.cells) :=
    {d : EmittedReport a U u p dir offsets ctl start ports E I P (Fin rs.length) wp wd B J //
      d.FundedFacts emission decl label receiver (fun i => rs[i.val].width) home layout payload seed
        native owner index want directory}
  let originalReceiver := NativeDemands.receiver network cell edge port dir original live gap destination
  let paddedReceiver := NativeDemands.receiver network cell padded port dir original live gap destination
  reportAt (NativeDemands.rows network cell padded port dir original live gap) paddedReceiver →
    reportAt (NativeDemands.rows network cell edge port dir original live gap) originalReceiver := by
  intro padded reportAt originalReceiver paddedReceiver source
  have same := NativeDemands.rows_cast_cables network cell edge bound port dir original live gap
  have receivers : HEq paddedReceiver originalReceiver := by subst physicalCount; rfl
  exact cast (rowFibre_eq same receivers reportAt) source

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalEmittedWriterPost.lean
section

/-! # The charged post-call return on the physically acquired report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

open BorderVNP.Cube.Physical BorderVNP.Cube.TeamRowClock BorderVNP.Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacketGeometry CellDispatch Packing.BundleDirectory
open DiagonalTallyCellReports.ReportDirectory

open TeamContraction VPVNP BurstRAM TeamContraction.ProcessorSlots BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment FiniteEvaluator

variable {teams n w r₀ clocks pinBits link inner : ℕ} {Edge : Type} {G : Wiring teams r₀ clocks pinBits link inner n Edge}
    {col : Fin pinBits → Bool} {ext : Exterior teams r₀ link → Bool}
    {pubs : Fin (teams+1) → Arg → Word w} {regs : Fin (teams+1) → Bank w} {args : Fin (teams+1) → UnitAddresses}
    (a : SignedTaskArena.Layout)
    (nodes : (i : Fin (teams+1)) → BootedPinStart SparseExterior.driver G pubs regs args col ext i)
    (active : PinStart.JointPrefix a.id (fun i => (nodes i).start)) (agent : Fin (teams+1))

local_atom "pub" => ((fun i => (nodes i).start) agent).pub
local_atom "frame" => (((fun i => (nodes i).start) agent).pub 0).val
local_atom "mac" => CompactMachine.install SparseExterior.driver n ((fun i => (nodes i).start) agent).routines
local_atom "v" => PinStart.visits a.id (fun i => (nodes i).start) (active agent)
local_atom "orig" => (v).reports.val.2.2
local_atom "buf" => (v).controls.val.2.2
local_atom "stages" => (argumentVisitsEquiv pub mac (v).reports.val.2.1 orig).symm (v).arguments
local_atom "f" => FragmentRows.Layout.fromFrame frame (readings orig)

open RoutingISA.Transmission TeamContraction.ProcessorSlots TeamContraction.JointHeader
open PackedHistoryCircuit RoutingISA.CompactMachine Diagonal.Layout Routing DiagonalTallyPacketEmit TeamScales BorderVNP.Cube.Tally
set_option maxHeartbeats 3300000
set_option maxRecDepth 7500

variable {a nodes active agent} (request : WriterPostRequest a nodes active agent)
    {E I P A : Type} [Fintype P] [Fintype A] {J : ℕ}
    (d : EmittedReport a (fun i => (nodes i).start) agent (active agent) request.directory request.offsets
      request.control request.liveStart request.portCount E I P A request.wp request.wd request.privateSize J)
    {wire : WireLayout (teams+1) r₀ link} {common : List Bool}
    {publicAt : HeaderExterior wire common → Fin (teams+1) → Arg → Word w}
    {macroAt : HeaderExterior wire common → Fin (teams+1) → TeamOpcode.Macros w 8}
    {regsAt : HeaderExterior wire common → Fin (teams+1) → Bank w}
    {memAt : HeaderExterior wire common → Fin (teams+1) → Memory w}
    {F : PreparationFrame G wire a.cube d.declaration common col publicAt macroAt regsAt memAt}
    {origin : HeaderExterior wire common} {proto : DiagonalTallyPacketEmit.Frame} {amount : ℕ}
    {route : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s)
      (greedyOwner teams a.cube.b a.cube.s d.label d.recv d.incoming)}

set_option quotPrecheck false
local_atom "scan" => a.controlRows agent.val frame request.offsets request.control request.liveStart request.portCount
local_atom "baseRows" =>
  sourceCells d.layout d.home d.payload agent.val ((scan).owner (readings d.emission.output)) d.external d.supply d.privateWidth d.digits

set_option maxHeartbeats 2200000 in
/-- Charge the native argument and private calls on this exact emitted report.
The protected banks, output registers, source writer and final clocks all
refer to the same recovered prefix. -/
theorem WriterPostRequest.finishEmitted
    (owned : F.ReturnedOwnershipAt a origin ext proto amount route (PinStart.ownedVisits (ar:=a.cube) (fun i => (nodes i).start) active))
    (window : d.Window request.limit request.budget)
    (layout : d.layout=reportLayout a.before a.after frame request.control a.p.parameters a.p.siteWidth a.p.bodyCap a.cube.stop)
    (directory : F.dataDir=request.directory)
    (marked : ∀ x∈baseRows, ∀ y∈x.bundles, ∀ z∈y.positions, z.parameter<2^w ∧ z.place<w)
    (geometry : SparseGeometry a f request.offsets request.control)
    (controls : ∀ i : Fin 37, readings orig (request.control+i.val)=a.controls i.val)
    (source : WriterPostRequest.PublishedWriter F origin request) :
    PinStart.ChargedPost a.id (fun i => (nodes i).start) request.budget a request.startup
      (6+3*request.gates+request.query) request.indexWidth (request.parameters+request.scalars) w
      ⌈publicWork (a.cube.n+1) request.alpha request.batch request.length (teams+1)⌉₊
      ⌈localWork (a.cube.n+1) request.logPower request.alpha request.exponent request.batch request.length (teams+1)⌉₊
      (cubeCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
        (argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s))
      (TeamRowClock.physicalCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s) active agent := by
  exact request.runAtOwner (label:=d.label) (recv:=d.recv) (incoming:=d.incoming) owned
    d.fit d.cells d.emission d.data d.patch d.row E I P inferInstance J d.layout d.home d.payload
    d.external d.supply d.privateWidth d.digits d.cursor d.seed d.issued window d.output_eq layout directory
    marked geometry controls source.fields source.geometry source.resident source.dimension source.portCount
    source.Port source.finite source.portWidth source.network source.cell source.edgeID source.portID source.originalSite
    source.nativePorts source.profileRegisters source.pinCost source.profileCost source.published source.epoch source.directory
    source.writerStart source.writerEnd source.finalMemory source.events source.writer source.written source.source

variable {decl₀ : LengthDeclaration a.cube.n a.cube.header.d}
    {labels : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d}
    {receiver : A → Fin a.cube.cells} {widths : A → ℕ}
    {F₀ : PreparationFrame G wire a.cube decl₀ common col publicAt macroAt regsAt memAt}
    {actualOwner : (Packet a.cube.n a.cube.header.d a.cube.header.blocks → Selector a.cube.n a.cube.K a.cube.h) →
      Fin a.cube.header.d → Fin (teams+1)}
    {route₀ : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) actualOwner}

set_option maxHeartbeats 1800000 in
/-- Use the coordinates recorded by the native report to apply the writer and
ownership of the registered frame to the very same charged emission. -/
theorem WriterPostRequest.finishRegisteredEmission
    (coordinates : (d.declaration,d.label,d.recv,d.incoming)=(decl₀,labels,receiver,widths))
    (ownerEq : actualOwner=greedyOwner teams a.cube.b a.cube.s labels receiver widths)
    (owned : F₀.ReturnedOwnershipAt a origin ext proto amount route₀
      (PinStart.ownedVisits (ar:=a.cube) (fun i => (nodes i).start) active))
    (window : d.Window request.limit request.budget)
    (layout : d.layout=reportLayout a.before a.after frame request.control a.p.parameters a.p.siteWidth a.p.bodyCap a.cube.stop)
    (directory : F₀.dataDir=request.directory)
    (marked : ∀ x∈baseRows, ∀ y∈x.bundles, ∀ z∈y.positions, z.parameter<2^w ∧ z.place<w)
    (geometry : SparseGeometry a f request.offsets request.control)
    (controls : ∀ i : Fin 37, readings orig (request.control+i.val)=a.controls i.val)
    (source : WriterPostRequest.PublishedWriter F₀ origin request) : request.Charge := by
  obtain ⟨hd,h⟩ := Prod.mk.inj coordinates
  obtain ⟨hl,h⟩ := Prod.mk.inj h
  obtain ⟨hr,hw⟩ := Prod.mk.inj h
  subst actualOwner decl₀ labels receiver widths
  exact request.finishEmitted d owned window layout directory marked geometry controls source

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarFundedReportAddresses.lean
section

/-! # Equal planner addresses for the funded source report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding RoutingISA.Pins VPVNP.BurstRAM RoutingISA.CompactMachine TeamSite
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open Diagonal.ExternalSew GridHosts
open scoped Classical BorderVNP.Epoch.Cube

open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round
open ResidueIndex ResidueBox
attribute [local instance] portFintype
attribute [local irreducible] Nat.clog UniversalMachine.programPrefix logWidth prefixCapacity
  FieldProcessor.freeWidth Fintype.equivFin
set_option maxRecDepth 8200
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

local_atom "r₁" => stretch b.ρ (l+1)
local_atom "R₁" => b.physical.teamsPred (l+1)
local_atom "w₁" => b.physical.word (l+1)
local_atom "ξ₁" => (scales.τ:ℝ)/5
local_atom "ℓ₁" => TeamScales.link (ξ₁) (R₁+1) (l+1)
local_atom "d₁" => CoverScale.initialDepth (Cube D) (r₁) (l+1)-1
local_atom "axes" => Fintype.card (Cube D)
local_atom "tiles" => GridHosts.tileCount axes (d₁)
local_atom "prog₁" => cube.signedSiteProgram paid
local_atom "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)

variable (grid : LocatedSignedGridAt cube b header (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local_atom "T₁" => epochs scales.τ (l+1)
local_atom "J₁" => (fan S)^T₁*tiles
local_atom "description" => seedDescriptionWidth (l+1) (r₁) axes (d₁) (header*logWidth (r₁) (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁) (Fintype.card (Direction axes))))
local_atom "cap₁" => SeedPlan.profileReserve (r₁) (l+1)
local_atom "ceiling₁" => geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) (r₁) (l+1)

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

local_atom "layout₁" => cal.frozenLayout chart reader chargeFit
local_atom "initial₁" => reader.startupArenaWith (n:=l+1) (reg:=64)
  (prog₁) (a₁) (ℓ₁) (layout₁).header
local_atom "located₁" => cal.locatedGateTable grid qpos position (initial₁)

local_atom "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local_atom "table₁" => (located₁).raw.reserve ceiling₁
local_atom "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local_atom "fresh₁" => (initial₁).next+7*(directory₁).candidates
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit


local_atom "planner" => cal.frozenPlannerTask grid qpos position chart reader chargeFit
local_atom "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local_atom "cells₁" =>
  CoverScale.sites (Cube D) (EnrichedOuter.depth S (d₁+1) T₁)
local_atom "cables₁" =>
  (boundaryShape S (d₁+1) T₁).edges+4*(R₁+1)*tiles
local_atom "live₁" => (R₁+1)*tiles



open RoutingISA.Evaluator.ScheduleClock TeamContraction.JointHeader
set_option maxRecDepth 16000
set_option maxHeartbeats 10500000
set_option cleanup.letToHave false


/-- Re-index the funded report once, from the planner's native cell and
cable counts to the equal literal dimensions of the issued field. The
physical prefix and the chosen source report retain the original directory. -/
noncomputable def SignedCalendarAt.atFundedReportAddresses {reportDirectory : Packing.Directory.Layout} :=
  let coordinates (dims : ℕ × ℕ) :=
    let table := RoutingOutputs.bases origin₁ dims.2 dims.1 (directory₁).entries
    (table.ends,RoutingOutputs.controlsBase origin₁ dims.2 dims.1 (directory₁).entries live₁,table.livePairs)
  let planned := cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit
  let native := ((planner).cube.cells,(planner).cube.cables)
  let literal := (cells₁,cables₁)
  have counts : native=literal :=
    congrArg (fun a : SignedTaskArena.Layout => (a.cube.cells,a.cube.cables)) planned.symm
  @FragmentRows.EmittedReport.atReportAddresses planner reportDirectory (coordinates native) (coordinates literal)
    live₁ (congrArg coordinates counts)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarOriginalRosterAddresses.lean
section

/-! # The original planner addresses of the supported funded roster -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM

/-- The same placed cells and sparse builder input at three specified
physical addresses: the row ends, control table, and live pairs. -/
abbrev RosterAtReportAddresses {w : ℕ} (a : SignedTaskArena.Layout) (team frame ports : ℕ)
    (pub : Arg → Word w) (mem : Memory w) (raw : ℕ → ℕ) (addr : ℕ × ℕ × ℕ) : Prop :=
  ∃ (Orig : Type) (placed : ℕ → CellPacket.Placed Orig) (geometry : ℕ → ℕ)
    (extras : ℕ → List CellSparse.Record) (input : SparseCallInput pub mem),
    ProducedRoster a (a.controlRows team frame addr.1 addr.2.1 addr.2.2 ports) raw placed geometry extras input

end RoutingISA.Evaluator.ScheduleClock

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding RoutingISA.Pins VPVNP.BurstRAM RoutingISA.CompactMachine TeamSite
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open Diagonal.ExternalSew GridHosts
open scoped Classical BorderVNP.Epoch.Cube

open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round
open ResidueIndex ResidueBox
attribute [local instance] portFintype
attribute [local irreducible] Nat.clog UniversalMachine.programPrefix logWidth prefixCapacity
  FieldProcessor.freeWidth Fintype.equivFin
set_option maxRecDepth 8200
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

local_atom "r₁" => stretch b.ρ (l+1)
local_atom "R₁" => b.physical.teamsPred (l+1)
local_atom "w₁" => b.physical.word (l+1)
local_atom "ξ₁" => (scales.τ:ℝ)/5
local_atom "ℓ₁" => TeamScales.link (ξ₁) (R₁+1) (l+1)
local_atom "d₁" => CoverScale.initialDepth (Cube D) (r₁) (l+1)-1
local_atom "axes" => Fintype.card (Cube D)
local_atom "tiles" => GridHosts.tileCount axes (d₁)
local_atom "prog₁" => cube.signedSiteProgram paid
local_atom "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)

variable (grid : LocatedSignedGridAt cube b header (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local_atom "T₁" => epochs scales.τ (l+1)
local_atom "J₁" => (fan S)^T₁*tiles
local_atom "description" => seedDescriptionWidth (l+1) (r₁) axes (d₁) (header*logWidth (r₁) (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁) (Fintype.card (Direction axes))))
local_atom "cap₁" => SeedPlan.profileReserve (r₁) (l+1)
local_atom "ceiling₁" => geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) (r₁) (l+1)

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

local_atom "layout₁" => cal.frozenLayout chart reader chargeFit
local_atom "initial₁" => reader.startupArenaWith (n:=l+1) (reg:=64)
  (prog₁) (a₁) (ℓ₁) (layout₁).header
local_atom "located₁" => cal.locatedGateTable grid qpos position (initial₁)

local_atom "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local_atom "table₁" => (located₁).raw.reserve ceiling₁
local_atom "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local_atom "fresh₁" => (initial₁).next+7*(directory₁).candidates
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit


local_atom "planner" => cal.frozenPlannerTask grid qpos position chart reader chargeFit
local_atom "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local_atom "cells₁" =>
  CoverScale.sites (Cube D) (EnrichedOuter.depth S (d₁+1) T₁)
local_atom "cables₁" =>
  (boundaryShape S (d₁+1) T₁).edges+4*(R₁+1)*tiles
local_atom "live₁" => (R₁+1)*tiles



open RoutingISA.Evaluator.ScheduleClock TeamContraction.JointHeader
set_option maxRecDepth 16000
set_option maxHeartbeats 10500000
set_option cleanup.letToHave false


/-- Read the original returned roster with the planner's row ends, control
address and live-pairs address. The literal geometry has equal coordinates. -/
theorem SignedCalendarAt.fundedRosterAtPlanner {w : ℕ} {pub : Arg → Word w} {mem : Memory w}
    {team frame : ℕ} {raw : ℕ → ℕ} :
    let coordinates (dims : ℕ × ℕ) :=
      let table := RoutingOutputs.bases origin₁ dims.2 dims.1 (directory₁).entries
      (table.ends,RoutingOutputs.controlsBase origin₁ dims.2 dims.1 (directory₁).entries live₁,table.livePairs)
    let native := ((planner).cube.cells,(planner).cube.cables)
    let literal := (cells₁,cables₁)
    ScheduleClock.RosterAtReportAddresses planner team frame live₁ pub mem raw (coordinates literal) →
      ScheduleClock.RosterAtReportAddresses planner team frame live₁ pub mem raw (coordinates native) := by
  intro coordinates native literal found
  have planned := cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit
  have counts : native=literal :=
    congrArg (fun a : SignedTaskArena.Layout => (a.cube.cells,a.cube.cables)) planned.symm
  exact (congrArg (fun dims => ScheduleClock.RosterAtReportAddresses planner team frame live₁ pub mem raw
    (coordinates dims)) counts).mpr found

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarFundedOriginalDemandRows.lean
section

/-! # The original incoming incidences of an emitted calendar report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding RoutingISA.Pins VPVNP.BurstRAM RoutingISA.CompactMachine TeamSite
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open Diagonal.ExternalSew GridHosts
open scoped Classical BorderVNP.Epoch.Cube

open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round
open ResidueIndex ResidueBox
attribute [local instance] portFintype
attribute [local irreducible] Nat.clog UniversalMachine.programPrefix logWidth prefixCapacity
  FieldProcessor.freeWidth Fintype.equivFin
set_option maxRecDepth 8200
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

local_atom "r₁" => stretch b.ρ (l+1)
local_atom "size₁" => stretch b.σ (l+1)
local_atom "R₁" => b.physical.teamsPred (l+1)
local_atom "w₁" => b.physical.word (l+1)
local_atom "ξ₁" => (scales.τ:ℝ)/5
local_atom "ℓ₁" => TeamScales.link (ξ₁) (R₁+1) (l+1)
local_atom "ec₁" => Wires.sortExponent (block (ξ₁) (l+1))
local_atom "budget₁" => adv (adviceScale b.σ b.ρ (l+1))
local_atom "pins₁" => (pairedTableParameters (l+1) (size₁)+2)*(budget₁+6)
local_atom "d₁" => CoverScale.initialDepth (Cube D) (r₁) (l+1)-1
local_atom "axes" => Fintype.card (Cube D)
local_atom "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
local_atom "geo₁" => cal.sites.choose
local_atom "prog₁" => cube.signedSiteProgram paid
local_atom "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)
local_atom "extra₁" => setupWidth (w₁+1) (l+1)+(prefixCapacity (r₁) 32 64 (w₁) (l+1)+1+a₁)
local_atom "tape₁" => tapeTemplate (R:=R₁) (r:=r₁) (link:=ℓ₁) (regs:=64) (w:=w₁)
  (e:=ec₁) (width:=w₁+1) (k:=l) (a:=extra₁) (prog₁) (geo₁).fits (pins₁)

variable (grid : LocatedSignedGridAt cube b header (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local_atom "T₁" => epochs scales.τ (l+1)
local_atom "copies₁" => TeamScales.width (l+1) scales.α

local_atom "tiles" => GridHosts.tileCount axes (d₁)
local_atom "J₁" => (fan S)^T₁*tiles
local_atom "description" => seedDescriptionWidth (l+1) (r₁) axes (d₁) (header*logWidth (r₁) (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁) (Fintype.card (Direction axes))))
local_atom "dir₁" => freeDirectory (R₁) (r₁)
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

local_atom "plan₁" => cal.seed.choose
local_atom "W₁" => cal.frozenWitness
local_atom "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local_atom "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local_atom "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local_atom "number₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local_atom "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local_atom "x₁" => fun _ : Unit => false

local_atom "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local_atom "selectedSites" => cal.frozenSites grid qpos position chart reader chargeFit
local_atom "P₁" => (signedProgram (cube.cubeID paid)).program
local_atom "free₁" => (selectedSites).enrichedFree prog₁ P₁ (l+1) ec₁ ℓ₁
local_atom "geoSeed" => ((plan₁).execute tape₁ order₁ position Unit).choose

open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyCellReports CellMacro.Generator
open Shortening.PublicCapacity Diagonal.CellEntries

local_atom "scalarIDs" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local_atom "ids" => (Fintype.equivFin (scalarIDs)).toEmbedding.trans Fin.valEmbedding
local_atom "labelIDs" => (ParseTable.numberedLabelEquiv ord l size₁).toEmbedding.trans Fin.valEmbedding
local_atom "bounds" => cal.frozenSpliceBounds grid
local_atom "seeds" => fun t i z => ((ExternalSew.RowTrace.seedNumber S (d₁+1) t i) z).val
local_atom "words" => (geoSeed).eval x₁
local_atom "matrices" => (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F
local notation3 (prettyPrint := false) "leafAt(" vs ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ vs x₁
local notation3 (prettyPrint := false) "histAt(" vs ")" => (packHistory (leafAt(vs)) (plan₁).compiled.machine.epoch T₁).Index
local notation3 (prettyPrint := false) "coreAt(" vs "," h ")" =>
  (plan₁).signedCoreDirectory prog₁ (geo₁).fits W₁ position labelIDs sites₁ edges₁ ports₁ vs
    words (leafAt(vs)).property seeds free₁ grid.count (Sum.inl : paid.Entry → scalarIDs) ids
    (bounds).2.1 h cube scales.α ξ₁ (bounds).1 (geo₁).literalSize (bounds).2.2 number₁ (selectedTask).p.privateGap
local notation3 (prettyPrint := false) "netAt(" vs "," h ")" =>
  EnrichedTape.network (pins := pins₁) prog₁ (geo₁).fits position free₁ grid.count
    (plan₁).compiled.machine (leafAt(vs)) rfl h
open Packing.RoutingOutputs Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical

set_option maxRecDepth 17000 in
set_option maxHeartbeats 13000000 in
set_option cleanup.letToHave false in
/-- On the original history, use the same funded native call on the unpadded
cable names. Its incoming rows, receiving cells and widths agree with the
original routed source. -/
noncomputable def SignedCalendarAt.fundedReportOnOriginalRows (values : matrices) (hist : histAt(values)) :=
  let planner := cal.frozenPlannerTask grid qpos position chart reader chargeFit
  let core := coreAt(values,hist)
  let network := EnrichedTape.network (pins:=pins₁) prog₁ (geo₁).fits position free₁ grid.count
    (plan₁).compiled.machine (leafAt(values)) rfl hist
  let original := originalDescriptionRows (plan₁).compiled.machine (leafAt(values)) hist dir₁ rfl order₁
  let live := (Equiv.refl (FreeBlock R₁ tiles)).toEmbedding
  let count := cal.frozenFundedCableCount grid qpos position chart reader chargeFit values hist
  @RoutingISA.FragmentRows.EmittedReport.atOriginalDemandRows planner _ core.edgeRows planner.cube.cables
    ((R₁+1)*tiles) (FreeBlock R₁ tiles) (inferInstanceAs (Fintype (Fin (R₁+1) × Fin tiles))) _
    network core.cell core.edgeID count core.portID dir₁ original live planner.p.privateGap

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalIssuedReportDataFromHistory.lean
section

/-! # Constructing the concrete signed report frame from the issued packet and its original history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

open BorderVNP.Cube.Physical BorderVNP.Cube.TeamRowClock BorderVNP.Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacketGeometry CellDispatch Packing.BundleDirectory
open DiagonalTallyCellReports.ReportDirectory

open TeamContraction BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment FiniteEvaluator

variable {teams n w : ℕ} (a : SignedTaskArena.Layout)
    (id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ)
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) {agent : Fin (teams+1)} (p : (U agent).Prefix id)

local_atom "pub" => (U agent).pub
local_atom "frame" => ((U agent).pub 0).val
local_atom "mac" => CompactMachine.install SparseExterior.driver n (U agent).routines
local_atom "v" => PinStart.visits id U p
local_atom "orig" => (v).reports.val.2.2
local_atom "buf" => (v).controls.val.2.2
local_atom "stages" => (argumentVisitsEquiv pub mac (v).reports.val.2.1 orig).symm (v).arguments
local_atom "f" => FragmentRows.Layout.fromFrame frame (readings orig)

variable {fit : (FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits id U p).reports.val.2.2)).Fits w
      (readings (PinStart.visits id U p).reports.val.2.2)}
    {cells : a.fragments.cells=(FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits id U p).reports.val.2.2)).cells}
    (e : SparseEmission a (FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits id U p).reports.val.2.2))
      (PinStart.visits id U p).reports.val.2.2 fit cells)
    {offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool} (dir : Packing.Directory.Layout)
set_option quotPrecheck false
local_atom "R" => a.controlRows agent.val frame offsets ctl live ports
local_atom "raw" => readings e.output
local_atom "num" => (R).before raw (R).cells
local_atom "idx" => globalCell (R).toLayout raw
variable (patch : SparsePatch (w:=w) (Fin dir.entries) (a.controlRows agent.val ((U agent).pub 0).val offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((a.controlRows agent.val ((U agent).pub 0).val offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
      SparseCell a (FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits id U p).reports.val.2.2))
        (PinStart.visits id U p).reports.val.2.2 data i.val)
local_atom "src" => Batch.produced R raw patch.placed patch.geometry patch.extra
local_atom "field" => SparseEmission.globalCells (team:=agent.val) («frame»:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live)
  (ports:=ports) e row
local_atom "os" => fun i => field (idx i)
local_atom "sl" => batchLayout a frame ctl num
local_atom "task" => fun i => ((os) i).typed sl (src i).typed
local_atom "logical" => fun c => SparseExterior.logicalCell (patch.placed c) (patch.extra c) (field c).field

variable {E I P A : Type} [Fintype P] [Fintype A] {wp wd copies H B : ℕ}
    (D : LengthDeclaration a.cube.n a.cube.header.d)
    (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d)
    (recv : A → Fin a.cube.cells) (incoming : A → ℕ) (assigned : ℕ → ℕ)
    {J : ℕ} (L : ReportLayout) (home : Fin J → Fin a.cube.cells) (payload : Fin J → ReportBundle)
    (eb supply privateWidth : ℕ → ℕ) (digits : ℕ → Fin L.gadgets → Fin L.countWidth → Bool)
    {q : ReportCursor}
local_atom "baseRow" => sourceCell L home payload eb supply privateWidth digits
local_atom "baseReports" => sourceCells L home payload agent.val ((R).owner raw) eb supply privateWidth digits
variable (seed : PreparedReportInput ((U agent).pub) (PinStart.visits id U p).controls.val.2.2
    (sourceCells L home payload agent.val ((a.controlRows agent.val ((U agent).pub 0).val offsets ctl live ports).owner
      (readings e.output)) eb supply privateWidth digits) q dir.description)
local_atom "tape" => seed.returnedTape (v).reports
local_atom "position" => returnedTapePosition R raw baseReports
local_atom "atReported" => fun c : ℕ => (baseRow c).withTape tape (position c)
local_atom "sample" => fun c : Fin a.cube.cells => (atReported) c.val
local_atom "actualReports" => ((assignedReportReturnEquiv seed mac (v).controls.val.2.1).symm (v).reports).val
local_atom "physOwner" => greedyOwner teams a.cube.b a.cube.s label recv incoming


open CellPacketGeometry.History CellPacketGeometry.History.Native Packing.Inherited FrozenTape

variable {nr cap oldWidth tieWidth : ℕ} {OldAT OldBT TieAT TieBT Z : Type}
variable (oldSchema : FrozenTape.Schema OldAT OldBT) (tieSchema : FrozenTape.Schema TieAT TieBT)
    (input : Fin dir.entries ↪ Fin nr) (known : Fin nr → List (List Factor))
    (oldCap : ∀ j, (oldSchema.tags j).length≤cap) (tieCap : ∀ j, (tieSchema.tags j).length≤cap)
    (privateArgs : Fin (a.cube.cells+1) → E) (reportArgs : Fin (a.cube.cells+1) → List (List E)) (arg : E → ℕ)
    (oldPins : Pins OldAT OldBT oldWidth → Bool) (tiePins : Pins TieAT TieBT tieWidth → Bool)
    (originCell : Fin nr → Fin a.cube.cells) (off box : Fin nr → ℕ) (pointer : Fin dir.entries → Z)
    (base : ℕ → ℕ) (slot : Fin dir.entries → ℕ) (factors : Fin dir.entries → List Factor)
local_atom "G" => History.directory oldSchema tieSchema (originalBoxes input known) oldCap tieCap
  privateArgs reportArgs arg oldPins tiePins originCell off box
local_atom "T₀" => History.template oldSchema tieSchema (originalBoxes input known) oldCap tieCap privateArgs reportArgs

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 6000 in
/-- Assemble the source record on the already obtained typed call. Header
and geometry bounds are derived from the original live sorted packet, and
report fields are taken from the actually prepared owned-cell scanner. -/
noncomputable def SparseEmission.IssuedReportData.fromHistory {hdr : ℕ}
    (source : SparseEmission.NativeInputAt id U p e patch row dir.description)
    (hf : a.cube.cells+1+(G).words.length+(a.cube.cells+1)≤2^wp)
    (hs : a.cube.cells+1+(Schema.coords ((G).referenceRows pointer).length).length+(a.cube.cells+1)≤2^wd)
    (moved : patch.placed=Terminal.placeAt (signedPlaces (a:=a) (ctl:=ctl) (H:=hdr) G pointer base slot factors R raw hf hs))
    (count : ∀ c : Fin a.cube.cells, ∃ b, (G).reports c.castSucc=DiagonalTallyCellReports.countFields b L.gadgets L.countWidth)
    (bodies : ∀ j, hdr+(boxBody (factors j)).length≤dir.description)
    {group : Fin a.cube.header.d → Fin (teams+1)} {family : TeamRows.Returns (Fin (teams+1)) a.cube w}
    {rowBits : Symbols a.cube.header.d → List Bool}
    {assignment : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) physOwner}
    (observed : ObservedOwned a.cube D group family physOwner rowBits assignment)
    {headerBits : ℕ} (header : Fin J → Packing.BottomReports.BundleHeader)
    (room : a.OpenRoom frame offsets ctl live ports J (2^headerBits) w)
    (place : OpenSuffix.Placement (a.openInputs agent.val frame offsets ctl live ports J headerBits home header)
      a.cube a.before frame (readings (v).owned.val.2.2))
    (ready : OpenSuffix.Ready (a.openInputs agent.val frame offsets ctl live ports J headerBits home header)
      frame (readings (v).owned.val.2.2) w)
    (ptr : readings orig (frame+92)=ctl)
    (ownerWord : ∀ c : Fin a.cube.cells, readings (v).owned.val.2.2 (a.cube.hostDirectory+2*c.val)=
      ((physOwner) assignment.1 (label c (chosen a.cube.b a.cube.s assignment.1))).val)
    {z ne np nc : ℕ} {bits : P → ℕ} (N : Network z P bits) (host : N.Site → Fin a.cube.cells)
    (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np) (ord : N.CrossingEdge host ≃ Fin nc)
    (cables : CableRows N host edge port (f).host (readings orig))
    (pp lp : ℕ → ℕ × ℕ)
    (physicalRows : (List.range (f).count).map ((f).row (readings orig))=dir.directory pp lp)
    (located : RowLocations (dir.directory pp lp) (Fin.val : Fin a.cube.cells → ℕ) recv incoming)
    (originalSent : ∀ j, (pp j.val).1=(originCell (input j)).val)
    (bundleEntry : Fin J ↪ Fin dir.entries) (sentTo : ∀ j, (pp (bundleEntry j).val).1=(home j).val)
    (literal : 0<dir.literal/2) (descriptionFits : dir.description≤dir.literal/2)
    (pairBound : ∀ pair, load (cablePair ord (crossSrc N host) (crossDst N host) label)
      (crossWidth N host ∘ ord.symm) pair ≤ a.cube.header.blocks*(a.cube.h*a.cube.b))
    (tailTable : a.before.tailWidths=L.tailWidths)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter frame ctl D.1) L baseReports q)
    (emitExtras : patch.extra=seedExtras (visitedReportRows R raw baseRow) q)
    (sourceMarks : ((c : {c : Fin a.cube.cells // (group (label c D.1)).val=agent.val}) × UsePositions (((sample) c.val).bundles)) ↪
      Diagonal.CellEntries.PowerSlot (Fin copies) (Fin H) B) :
    SparseEmission.IssuedReportData (E:=E) (I:=History.Field cap) (P:=P) (wp:=wp) (wd:=wd) (copies:=copies) (H:=H) (B:=B)
      a id U p e dir patch row D label recv incoming L home payload eb supply privateWidth digits seed := by
  let table : LiveWords.Template E (History.Field cap) (Fin dir.entries) (History.roster nr oldSchema tieSchema).length (a.cube.cells+1) := T₀
  let owner := cellOf oldSchema tieSchema oldPins tiePins originCell
  let fields := fun i => scalarArgs (cap:=cap) oldSchema tieSchema oldPins tiePins off box ((History.roster nr oldSchema tieSchema).get i)
  have geometry : Nonempty (dir.OriginalBoxRows pp (fun c : Fin a.cube.cells => patch.placed c.val)) ∧
      TypedBatch.SourceFootprint (fun c : Fin (a.cube.cells+1) => patch.placed c.val) (table.directory owner arg fields) ∧
      (a.cube.cells+1)+table.atoms.length+(a.cube.cells+1)≤2^wp ∧
      (a.cube.cells+1)+(Schema.coords table.chunkLabels.length).length+(a.cube.cells+1)≤2^wd ∧
      (∀ c : Fin a.cube.cells, (patch.placed c.val).reports.length=L.gadgets) ∧
      (∀ c : Fin a.cube.cells, ∀ ds ∈ (patch.placed c.val).reports, ds.length=L.countWidth) ∧
      (∀ c : ℕ, ∀ j, (patch.placed c).headerWidth+(boxBody ((patch.placed c).factors j)).length≤dir.description) :=
    issuedSourceGeometry (a:=a) (wp:=wp) (wd:=wd) (ctrl:=ctl) (hdr:=hdr) dir oldSchema tieSchema
      input known oldCap tieCap privateArgs reportArgs arg oldPins tiePins originCell off box pointer base slot factors R raw
      hf hs patch.placed moved pp originalSent L count bodies
  clear_value table owner fields
  let boxes := geometry.1.some
  have shape := geometry.2.1
  have pubCap := geometry.2.2.1
  have descCap := geometry.2.2.2.1
  have counts := geometry.2.2.2.2.1
  have width := geometry.2.2.2.2.2.1
  have extent := geometry.2.2.2.2.2.2
  exact ⟨source.native,source.roster,source.owned,source.tasks,source.facts,source.address,
    group,family,rowBits,assignment,observed,headerBits,header,room,place,ready,ptr,ownerWord,
    z,(History.roster nr oldSchema tieSchema).length,ne,np,nc,bits,N,host,edge,port,ord,cables,pp,lp,
    physicalRows,located,boxes,bundleEntry,sentTo,literal,descriptionFits,pairBound,
    table,owner,arg,fields,shape,pubCap,descCap,counts,width,(fun c _ _ j => extent c j),tailTable,alloc,emitExtras,sourceMarks⟩

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalDispatchReportPacketCells.lean
section

/-! # The complete original report scan on the labels of the signed packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM ScheduleClock SignedTaskArena DiagonalTallyAllocation DiagonalTallyCellReports
open DiagonalTallyCellReports.ReportDirectory FiniteEvaluator FragmentRows TeamContraction
open BorderVNP.Cube Physical Physical.NativeAssignments Packing.RoutingOutputs Packing.BottomReports

variable {R sites ports w : ℕ} {t : SignedTaskArena.Layout} {u : Fin (R+1)}
    {address base : ℕ} {home : Fin sites → Fin t.cube.cells}
local_atom "ctrl" => controlsBase address t.cube.cables t.cube.cells sites ports
local_atom "chart" => reportLayout t.before t.after base ctrl
  t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop

/-- Transport all prepared and allocated report cells together along equality of
the registered and resident owner words at every numeric cell address. -/
theorem DispatchReportRows.atOwnerWords {resident packet : ℕ → ℕ}
    {pub : Arg → Word w} {control : Memory w} {payload original : Fin sites → ReportBundle}
    {digits : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool}
    {axis : Fin (t.cube.n+1)} {description : ℕ} {prior after bank supply width : ℕ → ℕ}
    {samples : ℕ → Fin (chart).gadgets → Fin (chart).countWidth → Bool}
    (recorded : DispatchReportRows t u (ports:=ports) address base home pub control payload digits axis description
      prior after (sourceCells chart home original u.val resident bank supply width samples))
    (names : packet=resident) :
    DispatchReportRows t u (ports:=ports) address base home pub control payload digits axis description
      prior after (sourceCells chart home original u.val packet bank supply width samples) := by
  subst packet
  exact recorded


/-- Retain both preparations, allocations, tail widths and supplemental words
on the full list of original cells when the packet names its resident labels. -/
theorem DispatchReportRows.atPacketLabel
    {owner : (Packet t.cube.n t.cube.header.d t.cube.header.blocks → Selector t.cube.n t.cube.K t.cube.h) →
      Fin t.cube.header.d → Fin (R+1)}
    {resident packet : Fin t.cube.cells → Label (t.cube.n+1) t.cube.header.d}
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owner}
    {pub : Arg → Word w} {control : Memory w} {payload original : Fin sites → ReportBundle}
    {digits : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool}
    {axis : Fin (t.cube.n+1)} {description : ℕ} {prior after bank supply width : ℕ → ℕ}
    {samples : ℕ → Fin (chart).gadgets → Fin (chart).countWidth → Bool}
    (recorded : DispatchReportRows t u (ports:=ports) address base home pub control payload digits axis description
      prior after (sourceCells chart home original u.val (routedOwnerWord t.cube owner resident q) bank supply width samples))
    (names : packet=resident) :
    DispatchReportRows t u (ports:=ports) address base home pub control payload digits axis description
      prior after (sourceCells chart home original u.val (routedOwnerWord t.cube owner packet q) bank supply width samples) := by
  subst packet
  exact recorded

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeSavedPlacement.lean
section

/-! # Retaining the same sparse source's public placement on a booted calendar -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

variable {teams n w axes b h K symbols : ℕ} (id : TableEntry axes b h K symbols → ℕ)
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) {agent : Fin (teams+1)} (p : (U agent).Prefix id)
local_atom "pub" => (U agent).pub
local_atom "mac" => CompactMachine.install SparseExterior.driver n (U agent).routines
local_atom "visit" => PinStart.visits id U p
local_atom "stages" => (argumentVisitsEquiv pub mac (visit).reports.val.2.1 (visit).reports.val.2.2).symm (visit).arguments
local_atom "bank" => (stages).2.1.val.2.1

variable {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f orig fit cells) {team frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
    {Site : Type}

set_option quotPrecheck false
local_atom "R" => a.controlRows team frame offsets ctl live ports
local_atom "raw" => readings e.output
local_atom "num" => (R).before raw (R).cells
local_atom "idx" => globalCell (R).toLayout raw
variable (patch : SparsePatch (w:=w) Site (a.controlRows team frame offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((a.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
      SparseCell a f orig data i.val)
local_atom "src" => Batch.produced R raw patch.placed patch.geometry patch.extra
local_atom "field" => SparseEmission.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live)
  (ports:=ports) e row
local_atom "os" => fun i => field (idx i)
local_atom "sl" => batchLayout a frame ctl num
local_atom "task" => fun i => ((os) i).typed sl (src i).typed
local_atom "logical" => fun c => SparseExterior.logicalCell (patch.placed c) (patch.extra c) (field c).field

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in

open CellPacketGeometry CellPacketGeometry.SiteWords CellPacketGeometry.History.Native

/-- Reveal the original returned geometric shape, added records, and field of
the exact launched native source. These are held for the original cell-bank
readback, on the same emitter used to certify each owned private call. -/
theorem SparseEmission.NativeInputAt.savedPlacement {description tags cellsN : ℕ}
    {directory : BorderVNP.CellPacketGeometry.SiteWords.Directory (Fin tags) Site (cellsN+1)} (launch : SparseEmission.NativeInputAt id U p e patch row description)
    (shape : ∃ pl : Fin (cellsN+1) → Placed Site, TypedBatch.SourceShape pl directory ∧ patch.placed=BorderVNP.CellPacketGeometry.History.Native.Terminal.placeAt pl) :
    ∃ (pl : Fin (cellsN+1) → Placed Site) (extra : ℕ → List Record) (view : ℕ → SparseExterior.Field),
      TypedBatch.SourceShape pl directory ∧ launch.native.logicalAt =
        fun c => SparseExterior.logicalCell (BorderVNP.CellPacketGeometry.History.Native.Terminal.placeAt pl c) (extra c) (view c) := by
  obtain ⟨pl,emitted,atOrdinal⟩ := shape
  refine ⟨pl,patch.extra,fun c => (field c).field,emitted,?_⟩
  rw [←atOrdinal]
  exact launch.logicalAt

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end
