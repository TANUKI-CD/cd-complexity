-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalReferenceDeclaredGroup
import OAI.Computability.BorderVNP.DiagonalPublishedFrontWindows
import OAI.Computability.BorderVNP.DiagonalLocalPacketFinish
import OAI.Computability.BorderVNP.DiagonalSignedReceivedSupplyRoom
import OAI.Computability.BorderVNP.DiagonalReturnedWriterReportFrame
import OAI.Computability.BorderVNP.DiagonalPinnedIssuedReportFrame
import OAI.Computability.BorderVNP.DiagonalBareTupleReportCut
import OAI.Computability.BorderVNP.CellPacketGeometryHistoryBus
import OAI.Computability.BorderVNP.DiagonalJointPublishedPinWriter
import OAI.Computability.BorderVNP.FragmentDirectoryReturn
import OAI.Computability.BorderVNP.DiagonalCalendarTaskRoom
import OAI.Computability.BorderVNP.DiagonalSupportedReaderClock
import OAI.Computability.BorderVNP.CubeRouteCalibratedTable
import OAI.Computability.BorderVNP.CubeRouteCompletedPreparation
import OAI.Computability.BorderVNP.DiagonalSignedCalibratedWriters
import OAI.Computability.BorderVNP.CubeRouteCalibratedPinned
import OAI.Computability.BorderVNP.PackedRetainedSiteReportUse

set_option Elab.async true

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalJointWriterHost.lean
section

/-! # Delivery and retained host words of the chosen writer on a joint prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open RoutingISA.CompactMachine ProcessorSlots BorderVNP.Cube Physical Tally Scatter Scatter.Assignment FiniteEvaluator

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {wire : WireLayout (R+1) r link} {header : List Bool} {ar : CubeArena.Layout}
    {decl : LengthDeclaration ar.n ar.header.d} {pin : Fin d → Bool}
    {pub : HeaderExterior wire header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior wire header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior wire header → Fin (R+1) → Bank w}
    {mem : HeaderExterior wire header → Fin (R+1) → Memory w}
    (F : PreparationFrame G wire ar decl header pin pub mac reg mem)
    (x : HeaderExterior wire header) {hardware : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    (B : ∀ u, BootedPinStart SparseExterior.driver G (pub x) hardware args pin x.val u)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (a : PinStart.JointPrefix id (fun u => (B u).start))

local notation3 (prettyPrint := false) "V(" u ")" => PinStart.visits id (fun i => (B i).start) (a u)
local_atom "pins" => fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u)
local_atom "lib" => fun u => install SparseExterior.driver n (B u).start.routines

set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

/-- The physical relay and shared writers of a joint return are recovered on its own
routed registers, memory, and shared word, for any of the later owned reports. -/
theorem PreparationFrame.jointDelivery
    (installed : ∀ u, mac x u=(lib) u)
    (start : ∀ u, (reg x u,mem x u)=((B u).pins (a u).1).val.2) :
    ∃ (H : Fin (R+1) → TeamHistory w)
      (f : ReturnedDelivery G pin x.val wire F.dataDir F.privatePlacement F.livePlacement F.cellOwner
        F.origin F.stride H pins),
      f.table=F.tab ∧ f.row=F.row ∧ f.before=(fun u => readings (V(u)).profile.val.2.2) ∧
      SharedWriters f F.rows (F.source x) ∧
      (∀ u, (H u).pub=pub x u ∧ (H u).macros=(lib) u ∧ (H u).history.val.2=(V(u)).routing.val.2) ∧
      (∀ u, Pins.SubstitutionAt ((pins) u) (F.guess u) (H u).initial) ∧
      f.receivedRows F.rows F.group =
        readRouteRows F.row F.rows F.group (fun u => (V(u)).routing.val.2.2) := by
  have profiles := F.jointProfile x B id a installed start
  have ram := funext fun u => congrArg (fun z => z.2.2) (profiles u)
  have ready := F.initialized x
  rw [ram] at ready
  have emitted (u : Fin (R+1)) := F.emitted x u
  simp only [profiles] at emitted
  obtain ⟨H,f,table,rows,before,writer,actual,subst,read⟩ := ready.ownedDelivery lib (fun u => (V(u)).profile.val.2.1)
    (fun u => (V(u)).routing) emitted (F.fitted x) F.records F.count F.room
  exact ⟨H,f,table,rows,before,writer,actual,subst,read F.group⟩

variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)}
    {group : Fin ar.header.d → Fin (R+1)} {frame : ℕ} {guess : Fin (R+1) → ℕ → Bool}
    {dst ib hb sb : Fin (R+1) → ℕ}
    {epoch : ∀ y u, Returns epochPlacement (pub y u) (mac y u) (reg y u) (mem y u)}
    {published : ∀ y u, Returns Packing.Directory.ISA.program (pub y u) (mac y u)
      (epoch y u).val.2.1 (epoch y u).val.2.2}
    {bootFrame : HeaderExterior wire header → Fin (R+1) → BroadcastFrame}
    (received : ∀ y u, SignedPrep.HeaderWriterReceipt ar D pp lp owner decl group (G.pinLayout u (ib u) (hb u) (sb u))
      (bootFrame y u) (pub y u) (mac y u) (published y u).val.2.1 (published y u).val.2.2)
    (chosen : PreparationFrame.WriterProjection G wire ar D pp lp owner decl group frame header pin guess dst ib hb sb
      pub mac reg mem epoch published (fun y u => (received y u).endReg) (fun y u => (received y u).out)
      (fun y u => (received y u).events) (fun y u => (received y u).history) F)

variable {H : Fin (R+1) → TeamHistory w}
    {f : ReturnedDelivery G pin x.val wire F.dataDir F.privatePlacement F.livePlacement F.cellOwner F.origin F.stride H
      (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))}
    (writer : SharedWriters f F.rows (F.source x))
    {template : DiagonalTallyPacketEmit.Frame} {count : ℕ}
    (handoff : OwnedHandoff f F.rows (F.source x) ar decl F.group template id count
      (PinStart.ownedVisits (ar:=ar) (fun i => (B i).start) a))
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners}
    (observed : ObservedOwned ar decl F.group (PinStart.ownedVisits (ar:=ar) (fun i => (B i).start) a) owners
      (f.receivedRows F.rows F.group) q) (u : Fin (R+1))

include chosen writer handoff observed in
/-- The actual owned return retains the original publication below the header and
the data writer's output tables up to the routing records. The signed writer receipt
and the selected frame identify both input memories. -/
theorem PreparationFrame.WriterProjection.jointHostRetention :
    CubeAllocation.HostRetention ar (readings (pub x u) 0) (readings (published x u).val.2.2)
      (readings (received x u).history.dataInput) (readings (V(u)).owned.val.2.2) := by
  let W := (received x u).history
  have done := (received x u).done
  have primary : readings (pub x u) 0+112 ≤ ar.header.header := by
    have pubEq : pub x u=(H u).pub := handoff.pub u
    rw [pubEq]
    exact (handoff.room u).primary
  have rowFrame : F.rows.frame=readings (pub x u) 0 :=
    (handoff.frame u).trans (congrFun (congrArg readings (handoff.pub u)) 0).symm
  have keep (j : ℕ) (hj : j<ar.records) (extent : j<ar.header.header+13 ∨ ar.publicBase≤j)
      (not13 : j≠readings (pub x u) 0+13) (not46 : j≠readings (pub x u) 0+46) :
      readings (V(u)).owned.val.2.2 j=readings W.dataInput j := by
    have kept := writer.owned_output_static (F.frame x) handoff observed u j hj extent (rowFrame ▸ not13) not46
    have same : W.sharedInput j=W.dataInput j := by
      rw [W.dataImage done.emission.demand.ready,DataWriter.publish,Function.update_of_ne (show j≠(pub x u 0).val+13 from not13),
        Packing.Directory.ISA.putWords_outside _ _ _ _ (.inl (done.emission.demand.records ▸ hj))]
    exact kept.trans ((congrFun (chosen.image x u) j).trans (congrArg Fin.val same))
  obtain ⟨_,_,_,_,_,_,_,_⟩ := ar.writer_order
  refine ⟨primary,fun j hj n₁₃ n₄₆ => (keep j (by omega) (.inl (by omega)) n₁₃ n₄₆).trans
    (congrArg Fin.val (done.low j hj)),?_⟩
  intro j lo hi
  exact keep j hi (.inr lo) (by omega) (by omega)

open SignedTaskArena DiagonalTallyAllocation DiagonalTallyCellReports

include chosen writer handoff observed in
/-- On this prefix's own report memory, the native publisher, selected writer,
and signed reporter preserve the host pointers and compacted demand count. -/
theorem PreparationFrame.WriterProjection.jointReportWords
    (task : SignedTaskArena.Layout) (cube : task.cube=ar)
    {placed : Memory w} {base offsets ctl live ports bundles bits description : ℕ}
    (publishedAt : (published x u).val.2.2=Packing.Directory.ISA.publish placed
      (pub x u 0).val base (D.directory pp lp))
    (fits : (D.directory pp lp).length < 2^w)
    (host : Fin bundles → Fin task.cube.cells) (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {l : ReportLayout} {cs : List (ReportCell l)} {cur : ReportCursor} {banks : CellBanks.Layout}
    (seed : PreparedReportInput (pub x u) (V(u)).controls.val.2.2 cs cur description)
    (ready : OpenSuffix.Ready (task.openInputs u.val (pub x u 0).val offsets ctl live ports bundles bits host header)
      (pub x u 0).val (readings (V(u)).owned.val.2.2) w)
    (position : OpenSuffix.Placement (task.openInputs u.val (pub x u 0).val offsets ctl live ports bundles bits host header)
      task.cube task.before (pub x u 0).val (readings (V(u)).owned.val.2.2))
    (alloc : ReportAllocation task.before task.after banks l cs cur) (start : banks.bankStart=task.cube.cellBank) :
    let ram := readings (V(u)).reports.val.2.2
    ReportWords task (pub x u 0).val
      (readings (Packing.Directory.ISA.publish placed (pub x u 0).val base (D.directory pp lp)))
      (readings (received x u).history.dataInput) ram true ∧
      (FragmentRows.Layout.fromFrame (pub x u 0).val ram).count=(D.directory pp lp).length := by
  intro ram
  have keep := PreparationFrame.WriterProjection.jointHostRetention F x B id a received chosen writer handoff observed u
  rw (occs := .pos [1]) [←cube] at keep
  rw (occs := .pos [1]) [publishedAt] at keep
  have words := task.signed_report_words host header (V(u)).controls (V(u)).reports seed keep ready position alloc start
  exact ⟨words,words.compacted_count fits⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalIssuedWriterRetention.lean
section

/-! # The physical original writer and report frame of one issued prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP VPVNP.BurstRAM FiniteEvaluator DiagonalTallyAllocation DiagonalTallyCellReports
open DiagonalTallyRAM DiagonalTallyMaterialize BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Physical
open BorderVNP.Cube.Padding.Banks TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader
open TeamContraction.JointHeader.PositiveFields ScheduleClock Crossing TeamScales CellPacketGeometry
open RoutingISA.Transmission RoutingISA.CompactMachine CellMacro.Generator Diagonal.Layout
open Diagonal.ExternalSew.Fragments Routing Cube.Scatter Cube.TeamRows Cube.Scatter.Assignment
open DiagonalTallyPacketEmit SignedTaskArena
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500

variable {w R n : ℕ} (a : SignedTaskArena.Layout) (U : Fin (R+1) → PinStart SparseExterior.driver n w)
    (active : JointPrefix a.id U) (teamSlot : Fin (R+1))
    (offsets ctl live ports : ℕ)
local_atom "pub" => (U teamSlot).pub
local_atom "mac" => install SparseExterior.driver n (U teamSlot).routines
local_atom "V" => visits a.id U (active teamSlot)

variable {r sites pins link inner : ℕ} {Edge : Type} {G : Wiring R r sites pins link inner n Edge}
    {livePin : Fin pins → Bool} {wire : WireLayout (R+1) r link} {common : List Bool}
    {publicAt : HeaderExterior wire common → Fin (R+1) → Arg → Word w}
    {macroAt : HeaderExterior wire common → Fin (R+1) → TeamOpcode.Macros w 8}
    {regsAt : HeaderExterior wire common → Fin (R+1) → Bank w}
    {memoryAt : HeaderExterior wire common → Fin (R+1) → Memory w}
    {decl : LengthDeclaration a.cube.n a.cube.header.d}
    (F : PreparationFrame G wire a.cube decl common livePin publicAt macroAt regsAt memoryAt)
    (seen : HeaderExterior wire common) (ext : Exterior R r link → Bool)
    {owners : (Packet a.cube.n a.cube.header.d a.cube.header.blocks →
      Selector a.cube.n a.cube.K a.cube.h) → Fin a.cube.header.d → Fin (R+1)}
    {template : DiagonalTallyPacketEmit.Frame} {rows : ℕ} (route : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) owners)
    (atOwned : F.ReturnedOwnershipAt a seen ext template rows route (ownedVisits (ar:=a.cube) U active))


variable {writerReg writerEnd : Bank w} {entered after : Memory w} {events : List (TeamRAM.Event w)}
    (W : WriterHistory a.cube.n (Tally.selectorWidth a.cube.n a.cube.K a.cube.h) (U teamSlot).pub
      (install SparseExterior.driver n (U teamSlot).routines) writerReg entered events writerEnd after)
    (done : ReturnedWriters a.cube F.dataDir F.privatePlacement F.livePlacement F.cellOwner decl F.group
      (G.pinLayout teamSlot (F.inputBase teamSlot) (F.columnBase teamSlot) (F.referenceBase teamSlot)) W)
    (source : F.source seen teamSlot=readings W.sharedInput)

include atOwned done source in
/-- A reached owned scan retains the physical words of its own published
writer. Both sides name the same returned origin even when the selected
preparation uses a different index for it. -/
theorem issued_writer_host :
    CubeAllocation.HostRetention a.cube (pub 0).val (readings entered) (readings W.dataInput)
      (readings (V).owned.val.2.2) := by
  obtain ⟨H,f,writer,_,handoff,observed⟩ := atOwned
  have pubEq : pub=(H teamSlot).pub := handoff.pub teamSlot
  have primary : (pub 0).val+112 ≤ a.cube.header.header := by
    rw [pubEq]
    exact (handoff.room teamSlot).primary
  have frame : F.rows.frame=(pub 0).val :=
    (handoff.frame teamSlot).trans (congrFun (congrArg readings pubEq) 0).symm
  have retained (j : ℕ) (hj : j<a.cube.records)
      (extent : j<a.cube.header.header+13 ∨ a.cube.publicBase≤j)
      (n13 : j≠(pub 0).val+13) (n46 : j≠(pub 0).val+46) :
      readings (V).owned.val.2.2 j=readings W.dataInput j := by
    have kept := writer.owned_output_static (F.frame seen) handoff observed teamSlot j hj extent (frame ▸ n13) n46
    have low : W.sharedInput j=W.dataInput j := by
      rw [W.dataImage done.emission.demand.ready,DataWriter.publish,Function.update_of_ne n13,
        Packing.Directory.ISA.putWords_outside _ _ _ _ (.inl (done.emission.demand.records ▸ hj))]
    exact kept.trans ((congrFun source j).trans (congrArg Fin.val low))
  obtain ⟨_,_,_,_,_,_,_,_⟩ := a.cube.writer_order
  refine ⟨primary,fun j hj n13 n46 => (retained j (by omega) (.inl (by omega)) n13 n46).trans
    (congrArg Fin.val (done.low j hj)),?_⟩
  intro j lo hi
  exact retained j hi (.inr lo) (by omega) (by omega)

local_atom "rep" => (V).reports.val.2.2
local_atom "frag" => FragmentRows.Layout.fromFrame (pub 0).val (readings rep)

include atOwned done source in
/-- The original arbitrary issued prefix recovers its full fragment frame,
including the precise length of its own preparation frame's routed input
directory. The report may contain any submitted bits. -/
theorem issued_writer_report_frame
    {fit : (FragmentRows.Layout.fromFrame (pub 0).val (readings rep)).Fits w (readings rep)}
    {cells : a.fragments.cells=(FragmentRows.Layout.fromFrame (pub 0).val (readings rep)).cells}
    (e : FragmentRows.SparseEmission a frag rep fit cells)
    (A : StartupArena) {reserve axes groups cap width query guesses gates : ℕ}
    (addresses : a.FinishAddresses A ctl reserve axes groups cap width w query guesses gates)
    (atFrame : (pub 0).val=A.frame) (geometry : FragmentRows.SparseGeometry a frag offsets ctl)
    (controls : ∀ i : Fin 37, readings rep (ctl+i.val)=a.controls i.val)
    {J b : ℕ} (home : Fin J → Fin a.cube.cells) (headers : Fin J → Packing.BottomReports.BundleHeader)
    (ready : OpenSuffix.Ready (a.openInputs teamSlot.val (pub 0).val offsets ctl live ports J b home headers)
      (pub 0).val (readings (V).owned.val.2.2) w)
    (placement : OpenSuffix.Placement (a.openInputs teamSlot.val (pub 0).val offsets ctl live ports J b home headers)
      a.cube a.before (pub 0).val (readings (V).owned.val.2.2))
    {L : ReportLayout} {cs : List (ReportCell L)} {q : ReportCursor} {desc : ℕ}
    (seed : PreparedReportInput pub (V).controls.val.2.2 cs q desc)
    (allocated : ReportAllocation a.before a.after (a.cube.cellWriter (pub 0).val ctl decl.1) L cs q) :
    IssuedReportFrame a pub rep offsets ctl (F.dataDir.directory F.privatePlacement F.livePlacement).length := by
  have kept := issued_writer_host a U active teamSlot F seen ext route atOwned W done source
  have read := a.signed_report_words home headers (V).controls (V).reports seed kept ready placement allocated rfl
  exact e.issuedWriterFrame A addresses atFrame geometry controls W done read

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalVisitedRetainedReportWords.lean
section

/-! # Reading the selected writer's published words on its original report return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP VPVNP.BurstRAM FiniteEvaluator DiagonalTallyAllocation DiagonalTallyCellReports
open BorderVNP.Cube BorderVNP.Cube.Physical Packing Evaluator.ScheduleClock

variable {R n w : ℕ} (task : SignedTaskArena.Layout)
    (U : Fin (R+1) → PinStart SparseExterior.driver n w) {u : Fin (R+1)}
    (active : (U u).Prefix task.id)
local_atom "V" => visits task.id U active
local_atom "pub" => (U u).pub
local_atom "head" => (pub 0).val

/-- The report following the original return reads the initial directory from the
same placed memory using its actual public frame word. -/
theorem retainedReportWords
    {placed : Memory w} {first base : ℕ} {records : List Directory.Row}
    {written : ℕ → ℕ} (frame : first=head)
    (retained : CubeAllocation.HostRetention task.cube head
      (readings (Directory.ISA.publish placed first base records)) written (readings (V).owned.val.2.2))
    {J bankBits offsets ctl live ports : ℕ} (home : Fin J → Fin task.cube.cells)
    (headers : Fin J → BottomReports.BundleHeader)
    (ready : OpenSuffix.Ready (task.openInputs u.val head offsets ctl live ports J bankBits home headers)
      head (readings (V).owned.val.2.2) w)
    (placement : OpenSuffix.Placement (task.openInputs u.val head offsets ctl live ports J bankBits home headers)
      task.cube task.before head (readings (V).owned.val.2.2))
    {L : ReportLayout} {cells : List (ReportCell L)} {q : ReportCursor} {width : ℕ}
    (seed : PreparedReportInput pub (V).controls.val.2.2 cells q width)
    {banks : CellBanks.Layout} (allocation : ReportAllocation task.before task.after banks L cells q)
    (start : banks.bankStart=task.cube.cellBank) :
    SignedTaskArena.ReportWords task head (readings (Directory.ISA.publish placed head base records)) written
      (readings (V).reports.val.2.2) true := by
  subst first
  exact task.signed_report_words home headers (V).controls (V).reports seed retained ready placement allocation start

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedProfileReportRows.lean
section

/-! # The signed source report list on the actual published geometric network -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM VPVNP.VerifierNetwork Crossing Packing Packing.BottomReports Packing.CellAddresses
open Packing.RoutingOutputs Packing.CellAddressCircuit Packing.CellAddressPhysical GeometryFrameEncoding
open Packing.Inherited ParseBatchSort DiagonalResidueRAM DiagonalTallyCellReports DiagonalTallyAllocation ReportDirectory
open Evaluator Evaluator.SignedPrep FiniteEvaluator

variable {dim sites np cb lb bits w frame origin next gap o R b : ℕ}
    {P σ : Type*} [Fintype P] [Fintype σ] {sizes : P → ℕ} (N : Network dim P sizes)
    (t : Layout) (cell : N.Site → Fin t.cube.cells) (state : N.Site → Site)
    (siteID : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields sites t.cube.cables np t.cube.cells cb lb bits σ) {x : σ → Bool}
    (D : Directory.Layout) (old : Fin D.entries → N.Site) (live : Fin (D.teams*D.sites) → P)
    (pp lp : ℕ → ℕ × ℕ) {profile placed : Memory w}
    (team : Fin (R+1)) (axis : Fin (t.cube.n+1)) (host : Fin D.entries → Fin t.cube.cells)
    (header : Fin D.entries → BundleHeader) (body original : Fin D.entries → List CellSparse.Factor)
    (src : Fin D.entries → ℕ → Bool)
local_atom "table" => bases origin t.cube.cables t.cube.cells D.entries
local_atom "ctrl" => controlsBase origin t.cube.cables t.cube.cells D.entries (D.teams*D.sites)
local_atom "pubMem" => readings (Directory.ISA.publish placed frame next (D.directory pp lp))
local_atom "report" => reportLayout t.before t.after frame ctrl t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local_atom "dir" => t.bundleLayout frame ctrl D.entries
local_atom "rows" => t.controlRows team.val frame (Bases.ends table) ctrl (Bases.livePairs table) (D.teams*D.sites)
local notation3 (prettyPrint := false) "physical" f => fun j => physicalBundle (header j) (body j) (original j) (f j)
local_atom "aux" => (fun v => Site.size (state v))
local_atom "key" => (fun v => Fin.val (cell v))

/-- The output widths in every row of the canonical report domain are the
ones on the actual network addressed after private placement and demand
publication. Source sampling may change every use flag and count digit. -/
theorem Layout.signedProfile_reportSource (input written returned : ℕ → ℕ)
    (entry : NativeEntry t.cube frame ctrl axis R input pubMem written)
    (keep : CubeAllocation.HostRetention t.cube frame pubMem written returned)
    (place : OpenSuffix.Placement
      (t.openInputs team.val frame (Bases.ends table) ctrl (Bases.livePairs table) (D.teams*D.sites) D.entries b host header)
      t.cube t.before frame returned)
    (space : t.OpenRoom frame (Bases.ends table) ctrl (Bases.livePairs table) (D.teams*D.sites) D.entries (2^b) w)
    (who : ℕ → ℕ) (chosen : ∀ c : Fin t.cube.cells, (t.cube.receivingOwner frame axis R input c.val).val=who c.val)
    (image : Image F (siteID ∘ old) (portID ∘ live) x origin (readings profile))
    (net : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c,(F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^bits)
    (privatePlace : (privateLayout frame origin t.cube.cables t.cube.cells D.entries D.description gap).Image
      (readings profile) D.entries (readings placed))
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin)
    (rest : Frame σ (Outputs o bits)) (width : bits ≤ w)
    (words : ∀ i : Fin ((t.cube.cells+(D.entries+t.cube.cells))+o),
      profile (origin+t.cube.cables*3+RoutingOutputs.count t.cube.cables t.cube.cells D.entries (D.teams*D.sites)+i.val)=
        word w (value fun j => (withPrivateViews F (siteID ∘ old) rest).eval x (.inl (i,j))))
    (digits : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool) :
    SameReportCells (directoryCells dir rows report host (physical src)
      (grouped dir host (physical src) (OpenSuffix.hostImage frame returned)) digits)
      (sourceCells report host (physical (fun _ _ => false)) team.val who
        (fun c => t.cube.cellBank+c*t.cube.cellStride) (fun c => suppliedSize N key c)
        (fun c => guessedSize N key c+siteSize N key c aux) (fun _ _ _ => false)) := by
  apply t.signedReport_sourceCells team axis host header body original src input pubMem written returned
    entry keep place space who _ _ chosen _ digits
  intro c
  have col := image.published_reportWidths N cell aux siteID edgeID portID F D old live pp lp net codes fit
    privatePlace low reserve rest width words c
  obtain ⟨g,s,p⟩ := Merged.CellKey.bankSizes N cell Fin.valEmbedding c state
  exact ⟨col.1.trans p.symm,col.2.trans (congrArg₂ Nat.add g s).symm⟩

/-- The address of each original site's private bank survives the physical
publication, the owned path, the cable scatter and the stable directory
grouping. The source ordinal is the one used by the public emitter. -/
theorem Layout.signedProfile_reportSiteBase (written returned : ℕ → ℕ)
    (keep : CubeAllocation.HostRetention t.cube frame pubMem written returned)
    (place : OpenSuffix.Placement
      (t.openInputs team.val frame (Bases.ends table) ctrl (Bases.livePairs table) (D.teams*D.sites) D.entries b host header)
      t.cube t.before frame returned)
    (space : t.OpenRoom frame (Bases.ends table) ctrl (Bases.livePairs table) (D.teams*D.sites) D.entries (2^b) w)
    (net : Represents N cell aux siteID edgeID portID F x)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^bits)
    (privatePlace : (privateLayout frame origin t.cube.cables t.cube.cells D.entries D.description gap).Image
      (readings profile) D.entries (readings placed))
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin)
    (rest : Frame σ (Outputs o bits)) (width : bits ≤ w)
    (words : ∀ i : Fin ((t.cube.cells+(D.entries+t.cube.cells))+o),
      profile (origin+t.cube.cables*3+RoutingOutputs.count t.cube.cables t.cube.cells D.entries (D.teams*D.sites)+i.val)=
        word w (value fun j => (withPrivateViews F (siteID ∘ old) rest).eval x (.inl (i,j))))
    (j : Fin D.entries) :
    grouped dir host (physical src) (OpenSuffix.hostImage frame returned)
      ((table).livePairs+2*(D.teams*D.sites)+t.cube.cells+j.val) =
        siteBase N cell (cell (old j)) siteID aux ⟨old j,rfl⟩ := by
  let a := (table).livePairs+2*(D.teams*D.sites)+t.cube.cells+j.val
  have stop : a<t.cube.header.header := by
    have h := space.controlEnd
    have hj := j.isLt
    dsimp only [a,controlsBase] at *
    omega
  have fromGrid := published_original_siteBase N cell aux siteID edgeID portID F D old pp lp net fit
    privatePlace low reserve rest width words j
  exact (t.open_bundle_low (team:=team.val) (b:=b) host header place a (stop.trans_le t.open_table_order.1)).trans
    ((keep.geometry space.liveLow a (by dsimp only [a]; omega) stop).trans fromGrid)

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPublishedBroadcastChecks.lean
section

/-! # One parsed processor authenticates the raw broadcast before route replay -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP BurstRAM RoutingISA RoutingISA.CompactMachine RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open RoutingISA.LocalRow PackedHistoryCircuit Packing Crossing _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {pub : Fin (R+1) → Arg → Word w}
    {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses} {ar : CubeArena.Layout}
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    {u : Fin (R+1)} (B : BootedPinStart SparseExterior.driver G pub reg args pin ext u)
local_atom "lib" => install SparseExterior.driver n B.start.routines
local_atom "frame₀" => G.transferFrame u (args u).header (args u).dst
local_atom "fields₀" => G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase
local_atom "Full" => Returns (withStartup pinGeometry) (pub u) lib (reg u)
  (processorMemory fields₀ w)
variable {dir : Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {pins : Pins.Layout} {mid : Memory w} {base : ℕ}
    {I : Type*} [Fintype I] {host : I → Fin ar.cells} {key : I ↪ ℕ} {width : I → ℕ}
    (writer : SlottedWriter ar dir pp lp pins (pub u) mid base host key width)
    (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ)
    (word : List Bool) (claims : List (List Bool)) (pad : ℕ) (raw : Broadcast ar.n ar.header.d ar.header.cap) (X : ℕ)
    (input : PinnedRawInput (ar:=ar) (D:=dir) (pp:=pp) (lp:=lp) (pub:=pub u) (slotted:=mid) (base:=base)
      (G.transferFrame u (args u).header (args u).dst) old fresh gates outputs bitWidth off ell controls word claims pad raw R X)

local_atom "dd" => dir.directory pp lp
local_atom "pubMem" => Directory.ISA.publish mid (pub u 0).val base dd
local_atom "sizes" => fun i : Fin (dd).length => (dd)[i.val].width

include writer input in
set_option maxRecDepth 5500 in
/-- The early returned frozen row image and its true pinned writer imply
the two declaration tests on every returning prefix at the same sampled pin.
The other processors' executions can be chosen afterwards. -/
theorem published_broadcast_checks (g : Fin B.start.guessWidth → Bool)
    (profile : (Fin B.start.guessWidth → Bool) ≃ Full)
    (spelling : ∀ v, (profile v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v)
    (scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) (pub u) lib (profile g).val.2.1 (profile g).val.2.2)
    (stored : scan.val.2.2=pubMem)
    {dim : ℕ} {Names : Type*} {bits : Names → ℕ} (N : Network dim Names bits)
    (tile : N.Site → Fin ar.cells) (recv : Fin (dd).length → Fin ar.cells)
    (placed : PublishedRowPlacement N tile recv sizes (pub u 0).val scan.val.2.2) (hd : 0<ar.header.d) :
    let label := meanPackedLabel N tile recv sizes (List.finRange ar.cells) ar.n ar.header.d hd
    ∀ code : B.start.Prefix id, code.1=g →
      declarationInRange raw ∧ broadcastAllowed R X ar.header.blocks ar.b ar.K ar.h label recv sizes raw := by
  intro label code chosenGuess
  have directory : Runs (pub u) lib (.seq PrivatePlacement.program Directory.ISA.program)
      (profile g).val.2.1 (profile g).val.2.2 scan.val.1 scan.val.2.1 pubMem := by
    rw [←stored]
    exact scan.property
  have boot := B.boot
  rw [siteLibrary_installed SparseExterior.driver n] at boot
  rw [stored] at placed
  obtain ⟨_,_,_,_,placement⟩ := placed
  subst g
  exact prepared_allowed frame₀ boot B.stable B.positive B.pins (fun v => (B.outputs v).1)
    profile spelling writer old fresh gates outputs bitWidth off ell controls word claims pad raw R X input
    id code.1 code.2 directory N tile recv sizes placement hd

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativePublishedBroadcastChecks.lean
section

/-! # Broadcast validation on the installed native program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP BurstRAM RoutingISA RoutingISA.CompactMachine RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open RoutingISA.LocalRow PackedHistoryCircuit Packing Crossing _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {pub : Fin (R+1) → Arg → Word w}
    {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses} {ar : CubeArena.Layout}
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    {u : Fin (R+1)} (B : BootedPinStart SparseExterior.driver G pub reg args pin ext u)
local_atom "lib" => install SparseExterior.driver n
  (TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n))
local_atom "frame₀" => G.transferFrame u (args u).header (args u).dst
local_atom "fields₀" => G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase
local_atom "Full" => Returns (withStartup pinGeometry) (pub u) lib (reg u)
  (processorMemory fields₀ w)
variable {dir : Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {pins : Pins.Layout} {mid : Memory w} {base : ℕ}
    {I : Type*} [Fintype I] {host : I → Fin ar.cells} {key : I ↪ ℕ} {width : I → ℕ}
    (writer : SlottedWriter ar dir pp lp pins (pub u) mid base host key width)
    (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ)
    (word : List Bool) (claims : List (List Bool)) (pad : ℕ) (raw : Broadcast ar.n ar.header.d ar.header.cap) (X : ℕ)
    (input : PinnedRawInput (ar:=ar) (D:=dir) (pp:=pp) (lp:=lp) (pub:=pub u) (slotted:=mid) (base:=base)
      (G.transferFrame u (args u).header (args u).dst) old fresh gates outputs bitWidth off ell controls word claims pad raw R X)

local_atom "dd" => dir.directory pp lp
local_atom "pubMem" => Directory.ISA.publish mid (pub u 0).val base dd
local_atom "sizes" => fun i : Fin (dd).length => (dd)[i.val].width

include writer input in
set_option maxRecDepth 5500 in
/-- The early checker uses the native installed library at the original
startup, for arbitrary substituted bits on this team. -/
theorem published_native_broadcast_checks (g : Fin B.start.guessWidth → Bool) :
    ∀ (profile : (Fin B.start.guessWidth → Bool) ≃ Full)
    (_spelling : ∀ v, (profile v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v)
    (scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) (pub u) lib (profile g).val.2.1 (profile g).val.2.2)
    (_stored : scan.val.2.2=pubMem)
    {dim : ℕ} {Names : Type*} {bits : Names → ℕ} (N : Network dim Names bits)
    (tile : N.Site → Fin ar.cells) (recv : Fin (dd).length → Fin ar.cells)
    (_placed : PublishedRowPlacement N tile recv sizes (pub u 0).val scan.val.2.2) (hd : 0<ar.header.d),
    let label := meanPackedLabel N tile recv sizes (List.finRange ar.cells) ar.n ar.header.d hd
    ∀ code : B.start.Prefix id, code.1=g →
      declarationInRange raw ∧ broadcastAllowed R X ar.header.blocks ar.b ar.K ar.h label recv sizes raw := by
  rw [← B.installed_routines]
  exact published_broadcast_checks id B writer old fresh gates outputs bitWidth off ell controls word claims pad raw X input g

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReturnedWriterChecks.lean
section

/-! # Range and capacity checks on the signed directory scan of a returning pin -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP BurstRAM RoutingISA RoutingISA.CompactMachine RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open RoutingISA.LocalRow PackedHistoryCircuit Packing Crossing _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {pub : Fin (R+1) → Arg → Word w}
    {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses} {ar : CubeArena.Layout}
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    {u : Fin (R+1)} (B : BootedPinStart SparseExterior.driver G pub reg args pin ext u)
local_atom "lib" => install SparseExterior.driver n
  (TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n))
local_atom "entry" => G.transferFrame u (args u).header (args u).dst
local_atom "fields₀" => G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase
local_atom "Full" => Returns (withStartup pinGeometry) (pub u) lib (reg u)
  (processorMemory fields₀ w)

variable {dir : Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {pins : Pins.Layout} {fields : Pins.ProcessorFields pins}
    {guess : ℕ → Bool} {pinRegs : Bank w} {pinMem : Memory w} {used frame base : ℕ}
    {I : Type*} [Fintype I] {host : I → Fin ar.cells} {key : I ↪ ℕ} {widths : I → ℕ}
    {old : Fin 81 → Word w} {fresh gates outputs bitWidth off ell controls : ℕ}
    {word : List Bool} {claims : List (List Bool)} {pad : ℕ} {raw : Broadcast ar.n ar.header.d ar.header.cap} {X : ℕ}
    {dim : ℕ} {Names : Type*} {bits : Names → ℕ} {N : Network dim Names bits} {tile : N.Site → Fin ar.cells}
    {recv : Fin (dir.directory pp lp).length → Fin ar.cells} {label : Fin ar.cells → Label (ar.n+1) ar.header.d}
    {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)} {owner : ℕ → Fin (R+1)}

local_atom "rows" => dir.directory pp lp
local_atom "sizes" => fun i : Fin (dir.directory pp lp).length => (dir.directory pp lp)[i.val].width

/-- The two native checks on the same scan that published the route rows and selected the writer. -/
theorem published_returned_scan_checks (g : Fin B.start.guessWidth → Bool)
    (profile : (Fin B.start.guessWidth → Bool) ≃ Full)
    (spelling : ∀ v, (profile v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v) {ret : Full}
    (source : Diagonal.ReturnedWriterScan ar dir rows pp lp fields entry guess (pub u) lib (profile g) ret
      pinRegs pinMem used frame base host key widths old fresh gates outputs bitWidth off ell controls word claims pad raw
      X N tile recv sizes label decl group owner) (hd : 0<ar.header.d)
    (code : B.start.Prefix id) (chosen : code.1=g) :
    declarationInRange raw ∧ broadcastAllowed R X ar.header.blocks ar.b ar.K ar.h
      (meanPackedLabel N tile recv sizes (List.finRange ar.cells) ar.n ar.header.d hd) recv sizes raw := by
  obtain ⟨_,epoch,published,mid,scan,_,stored,_,_,same,_,_,_,_,writer,pinned,placed,_⟩ := source
  exact published_native_broadcast_checks id B writer.some old fresh gates outputs bitWidth off ell controls word claims pad
    raw X pinned g profile spelling scan ((congrArg Prod.snd same).trans stored) N tile recv placed hd code chosen

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenPublishedPin.lean
section

/-! # Admitting a returned pin of the deployed signed reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BigOperators

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r rw pinWidth pc a link ec axes d : ℕ}
    (reader : ChosenReader chart (R+1) r rw rw rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
local_atom "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
local_atom "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)

variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (L : Routing.WireLayout (R+1) r link) {reserve o field : ℕ}
    (t : Table (Fin reserve ⊕ Fin 0) o field) (task : SignedTaskArena.Layout) (exteriorBudget : ℕ)

open Packing.RoutingOutputs CubeHeaderInstall
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Tally Cube.LabelIndex Cube.MeanChoice Crossing Packing CellAddresses
open Directory.PrivateBank CellAddressPhysical CellAddressCircuit RoutingISA.Evaluator LocalRow TeamContraction.JointHeader CompactMachine

set_option maxHeartbeats 2400000 in
/-- A returned dictionary pin on this reader's deployed site table has an
allowed raw declaration and a measured writer on the original selected bank.
The limit, labels, driver and all pointer words refer to this same return. -/
theorem ChosenReader.deployedFrozenSites_pin_writer :
    let tiles := GridHosts.tileCount axes d
    let capacity := seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
    let desc := seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget capacity)
    let A₀ := reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
    let dir := freeDirectory R r (StartupArena.literal A₀) link tiles
      (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) desc
    let gap := 7*(Directory.Layout.candidates dir)
    let fresh := StartupArena.next A₀+gap
    let origin := Allocation.dest fresh reserve (Table.size t) o field
    let query := Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth rw (paid.Entry ⊕ ι))
    let guesses := Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
      (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
    let _ordinary := SignedTaskArena.withOrdinary S (fun _ => task) A₀
      (fun _ => origin) (fun _ => 0) (fun _ => query) (fun _ => guesses) (fun _ => reader.gates)
    let routed := routingExtension (signedBudgetWords rw exteriorBudget)
      dir origin task.cube.cables task.cube.cells
    let places := fun u : Fin (R+1) => reader.frozenTaskPlacement task A₀ u routed
    let pinned := fun u : Fin (R+1) => CubeHeaderInstall.pinFields (places u).extension
      (Allocation.stop fresh reserve (Table.size t) o field rw) task.cube.header.d (task.cube.n+1)
      (task.cube.h*task.cube.b) task.cube.header.blocks reserve
      (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
    let off := StartupArena.literal A₀/4
    let ell := GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
    let sitePlace := fun u : Fin (R+1) => ReaderPlacement.inArena A₀
      (places u).valuation (places u).entry (places u).totals (Allocation.fields (pinned u) fresh reserve (Table.size t) o field off ell)
    let deployed := reader.deployedFrozenSites physical P S fit W pos sites edges ports
      copies bundles headerFactor L t task exteriorBudget
    let slot₀ := adviceOffsetWith physical r 32 64 rw (k+1)
    let packet₀ := fun u : Fin (R+1) => reader.packetAt (sitePlace u)
    let op₀ := fun u : Fin (R+1) => (A₀).operands u slot₀ (packet₀ u)
    let args := fun u : Fin (R+1) => (A₀).unitAddresses slot₀ (packet₀ u)
    let machine := wiringWith physical P deployed indexWidth link (k+1) ec fit
    let pub := (deployed).publicWords
    let registers := (deployed).registers
    let ar := task.cube
    let raw := SignedTaskArena.rawAddress A₀ (ar).header.profile (ar).n (ar).header.d (ar).header.cap
    let ctl := controlsBase origin (ar).cables (ar).cells (dir).entries ((dir).teams*(dir).sites)
    let tabs := bases origin (ar).cables (ar).cells (dir).entries
    ∀ (profile : List Bool) (claims : List (List Bool)) (pad : ℕ) (word : Broadcast (ar).n (ar).header.d (ar).header.cap)
    {dim nSites nPorts wordDepth portWidth bitWidth : ℕ} {Port σ : Type} [Fintype Port] [Fintype σ] {bits : Port → ℕ}
    (N : Network dim Port bits) (cell : N.Site → Fin (ar).cells) (amount : N.Site → ℕ)
    (siteID : N.Site ↪ Fin nSites) (edgeID : N.Edge ↪ Fin (ar).cables) (portID : Port ↪ Fin nPorts)
    (F : Fields nSites (ar).cables nPorts (ar).cells wordDepth portWidth bitWidth σ) {z : σ → Bool}
    (original : Fin (dir).entries ↪ N.Site) (live : (Fin (dir).teams × Fin (dir).sites) ↪ Port)
    (_liveWidth : ∀ l, bits (live l)=(dir).block) (bounds : dir.DestinationBounds)
    {col : Fin indexWidth → Bool} {extWire : Exterior R r link → Bool}
    (index : TableEntry (ar).n (ar).b (ar).h (ar).K (ar).s → ℕ)
    (crew : ∀ i, BootedPinStart SparseExterior.driver
      machine pub registers args col extWire i)
    (tuple : PinStart.JointPrefix index (fun i => (crew i).start)) (u : Fin (R+1)),
    let dataGap := task.p.privateGap
    let rr := NativeDemands.rows N cell edgeID portID dir original live dataGap
    let rcv := NativeDemands.receiver N cell edgeID portID dir original live dataGap bounds
    let sz := fun i : Fin (rr).length => (rr)[i.val].width
    let rowPriv := NativeDemands.privatePair N cell edgeID portID dir original live dataGap
    let rowLive := NativeDemands.livePair N cell edgeID portID dir original live dataGap
    let f₀ := (machine).transferFrame u ((args) u).header ((args) u).dst
    let sub := (tuple u).1
    let subRun := (crew u).pins sub
    let used := (crew u).used+traceCost (subRun).val.1
    let mac := install SparseExterior.driver (k+1) (crew u).start.routines
    let init := processorMemory
      ((machine).processorFields u col extWire ((args) u).ibase ((args) u).hbase ((args) u).starbase) rw
    let Full := Returns (withStartup pinGeometry) ((pub) u) mac ((registers) u) init
    let header := padded (spelling (profile++DeclarationBits.spelling word) claims) pad
    let axis := Fin.ofNat ((ar).n+1) (readCode ((ar).n+1) word.1)
    let decl := Prod.mk axis (fun (p : Sym2 (Fin (ar).header.d)) (j : Fin ((ar).n+1)) =>
      readCode ((ar).header.cap+1) (word.2 p j))
    let supply := Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells)
    let sWidth := Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => dataGap)
    let sId := reserveID (C := task.cube.cells) (suppliedID N cell edgeID portID)
    let host := Sum.elim supply (cell ∘ original)
    let key := numbered sId
    let sizes := Sum.elim sWidth (fun _ : Fin (dir).entries => (dir).description)
    let previous := routingExtension (task.extension raw u.val rw (signedBudgetWords rw exteriorBudget)) dir origin (ar).cables (ar).cells
    ∀ (_net : Represents N cell amount siteID edgeID portID F z) (_ids : ∀ c,(F.cells c).val=c.val)
    (_wireFit : ∀ c, guessedSize N cell c+siteSize N cell c amount+suppliedSize N cell c<2^bitWidth)
    (_hk : portWidth≤bitWidth) (_hb : bitWidth≤rw) (_positive : 0<(ar).cells)
    (_privateTail : (dir).entries*(dir).description≤(dir).teams*(dir).processors*((dir).literal/2))
    {pf : Pins.ProcessorFields (op₀ u).layout} {ad : AdviceLayout}
    (paths : (Fin (crew u).start.guessWidth → Bool) ≃ Full)
    (_spells : ∀ v,(paths v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v)
    (ret : Full) (_digits : ret.val.1.flatMap TeamRAM.Event.choices=List.ofFn sub)
    (_kept : BootResidence (F:=pf) A₀ u slot₀ (packet₀ u) f₀ ad ((pub) u) mac header init ((registers) u) sub ret.val.2.2)
    (_published : PublishedPin task dir N cell edgeID portID original live A₀ u slot₀ (packet₀ u) origin dataGap f₀ header pf
      ((pub) u) mac sub (subRun).val.2.1 (subRun).val.2.2 ret.val.2.1 ret.val.2.2 used (traceCost ret.val.1))
    (_img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) z origin (readings ret.val.2.2))
    (_controls : ∀ j : Fin 37, readings ret.val.2.2 (ctl+j.val)=task.controls j.val)
    (_shape : profile.length=reserve) (_length : (header).length=L.header) (_fitted : (op₀ u).Fits rw)
    (_ends : ctl+28≤(ar).header.header)
    (_words : Directory.ISA.wordBound (Directory.ISA.placementBound dir (tabs).privatePairs (tabs).livePairs (ar).cellStride)<2^rw)
    (_teamCount : (ar).teams=R+1) (_processors : 0<r)
    (guard : SelectedRawWriterRoom ar dir rw exteriorBudget (A₀).next reserve (Table.size t) o field)
    (_sparse : ExternalSew.intercellWidth N cell≤2*(dir).teams*exteriorBudget)
    {α ξ : ℝ} (_table : RouteTableInputs ar dir α ξ (k+1) rw (A₀).frame link),
    let label := meanPackedLabel N cell rcv sz (List.finRange (ar).cells) (ar).n (ar).header.d (Nat.zero_lt_of_lt guard.two)
    let mass := declarationWeight (ar).header.blocks (ar).b (ar).K (ar).h decl label rcv sz
    let group := fun j : Fin (ar).header.d => TeamNative.owner R mass j.val
    let owner := fun c : ℕ => if h:c<(ar).cells then group (label ⟨c,h⟩ axis) else 0
    paths sub=ret ∧ declarationInRange word ∧
      broadcastAllowed R exteriorBudget (ar).header.blocks (ar).b (ar).K (ar).h label rcv sz word ∧
    ∃ (epoch : Returns epochPlacement ((pub) u) mac (subRun).val.2.1 (subRun).val.2.2)
      (published : Returns Directory.ISA.program ((pub) u) mac epoch.val.2.1 epoch.val.2.2) (mid : Memory rw)
      (scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) ((pub) u) mac
        (paths sub).val.2.1 (paths sub).val.2.2),
      let L := LabelIndex.layout (A₀).frame (readings scan.val.2.2)
      epoch.val.2.2=mid ∧ published.val.2.2=Directory.ISA.publish mid ((pub) u 0).val (A₀).next rr ∧
      epoch.val.1.flatMap TeamRAM.Event.choices=[] ∧
      used+traceCost epoch.val.1+traceCost published.val.1≤traceCost ret.val.1+deliveryScanTicks (dir).entries (dir).teams (dir).sites ∧
      scan.val.2=published.val.2 ∧ traceCost scan.val.1≤deliveryScanTicks (dir).entries (dir).teams (dir).sites ∧
      ProfileRouteInputs pf f₀ ((pub) u) (Pins.extendGuess sub) published.val.2.2 ∧
      pf.header.length=((pub) u 0).val ∧ (∀ count,TablePointers ((ar).table (A₀).frame count) (readings published.val.2.2)) ∧
      Nonempty (SlottedWriter ar dir rowPriv rowLive (op₀ u).layout ((pub) u) mid (A₀).next host key sizes) ∧
      SignedPrep.PinnedRawInput («ar»:=ar) (D:=dir) (pp:=rowPriv) (lp:=rowLive) («pub»:=(pub) u) (slotted:=mid) (base:=(A₀).next)
        f₀ previous fresh (Table.size t) o field off ell ctl profile claims pad word R exteriorBudget ∧
      PublishedRowPlacement N cell rcv sz ((pub) u 0).val scan.val.2.2 ∧
      Nonempty (SignedPrep.HeaderWriterReceipt ar dir rowPriv rowLive owner decl group (op₀ u).layout f₀ ((pub) u) mac
        scan.val.2.1 scan.val.2.2) ∧
      L.cells=(ar).cells ∧ L.cableCount=(ar).cables ∧ L.deliveryCount=(rr).length ∧ L.labels=(ar).alphabet := by
  intro tiles capacity desc A₀ dir gap fresh origin query guesses ordinary routed places pinned off ell sitePlace deployed slot₀ packet₀ op₀ args machine pub registers ar raw ctl tabs
    profile claims pad word dim nSites nPorts wordDepth portWidth bitWidth Port σ _ _ bits
    N cell amount siteID edgeID portID F z original live liveWidth bounds col extWire index crew tuple u
    dataGap rr rcv sz rowPriv rowLive f₀ sub subRun used mac init Full header axis decl supply sWidth sId host key sizes previous
    net ids wireFit hk hb positive privateTail pf ad paths spells ret digits kept published img controls shape length fitted ends words teamCount processors guard sparse α ξ table
    label mass group owner
  have sun : exteriorBudget<2^rw := by
    calc exteriorBudget ≤ 1000000*exteriorBudget := Nat.le_mul_of_pos_left _ (by decide)
         _ ≤ 1000000*exteriorBudget*(R+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos R)
         _ < 2^rw := guard.scaled
  obtain ⟨pubEq,installed,budget,teams,procs,lit,links,dst,team⟩ := reader.deployedFrozenSites_publication physical P S fit W pos
    sites edges ports copies bundles headerFactor L t task exteriorBudget u sun
  have span : (A₀).next+7*(dir).candidates≤origin := by
    change fresh ≤ Allocation.dest fresh reserve (Table.size t) o field
    unfold Allocation.dest Allocation.temp
    omega
  exact joint_published_pin_writer task dir A₀ u slot₀ (packet₀ u) ((ordinary).publicWords u)
      (signedBudgetWords rw exteriorBudget) raw u.val rw fresh (Table.size t) o field off ell origin dataGap
      profile claims pad word exteriorBudget N cell amount siteID edgeID portID F original live liveWidth bounds
      index crew tuple u net ids wireFit hk hb positive (by decide : 0<2) privateTail pubEq paths spells ret digits
      kept published (by simpa only [shape] using installed) dst length fitted img (fun j => controls (j.castLE (by decide))) span ends
      ⟨teams,procs,lit,links⟩ words (by simpa only [shape] using guard.template) guard.two (guard.replay _ table.frameBefore) teamCount budget
      guard.million guard.scaled processors guard.rawSpace table (guard.labels _ sparse)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalParsedBroadcastAdmission.lean
section

/-! # The checked broadcast recovered from a parsed physical preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine SignedPrep Routing
open RoutingISA.LocalRow Transmission ProcessorSlots JointHeader PackedHistoryCircuit Packing Crossing
open BorderVNP.Cube Physical MeanChoice LabelIndex CellMacro.Generator

variable {R r t d link inner n w reserve dim tally : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (ar : CubeArena.Layout) (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (args : Fin (R+1) → UnitAddresses) (live : Fin d → Bool) (L : WireLayout (R+1) r link)
    (fixed : Block (R+1)) (hw : 0<w) (size : ∀ j, (args j).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ j, (G.transferFrame j (args j).header (args j).dst).Fits w (base j))
    (width : L.header=PositiveFields.width reserve ar.n ar.header.d ar.header.cap (R+1) dim tally)
    {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w}
    (B : (z : {ext // PositiveExterior G args live w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args live z.val u)
    (i : Fin d → Bool) (p : PositiveFields reserve ar.n ar.header.d ar.header.cap (R+1) dim tally)

set_option quotPrecheck false
local_atom "starts" => fun z u => (B z u).start
local_atom "ib" => fun u => (args u).ibase
local_atom "hb" => fun u => (args u).hbase
local_atom "sb" => fun u => (args u).starbase
local_atom "parsed" => ParsedPreCall G args live L fixed hw size base fit width starts ib hb sb
  (fun _ _ => rfl) id i p
local notation3 (prettyPrint := false) "sub(" u ")" => ((G.jointGuess ib hb sb).symm i u)
local notation3 (prettyPrint := false) "key(" witness ")" =>
  (positiveExteriorFieldsEquiv G args live L fixed hw size base fit width).symm ⟨p,(witness).1⟩

/-- Recover the original joint tuple and its exact substituted raw pin before
using the directory row image to read the gates of the broadcast validator. -/
noncomputable def restoredParsedBootPrefix (z : parsed) :
    PinStart.JointPrefix id (fun u => (B (key(z)) u).start) :=
  fun u => ⟨sub(u),z.2 u⟩

/-- Apply the deployed frozen tuple checker at precisely the exterior of the
parsed input. The retained public bits and the original private pins select
the same physical tuple on every processor. -/
theorem checkedParsedBootPrefix (allowed : Broadcast ar.n ar.header.d ar.header.cap → Prop)
    (deployed : ∀ ex : {ext // PositiveExterior G args live w ext},
      (∀ b, JointHeader.observed L ex.val b=p.bits) → PinStart.JointPrefix id (fun u => (B ex u).start) →
        declarationInRange p.cube ∧ allowed p.cube) (z : parsed) :
    declarationInRange p.cube ∧ allowed p.cube :=
  deployed (key(z)) z.1.property (restoredParsedBootPrefix G ar id args live L fixed hw size base fit width B i p z)

/-- A checked prefix reaches the lead processor's actual publication on the
same exterior and precisely the lead component of its substituted pin. -/
theorem checkedParsedLead (allowed : Broadcast ar.n ar.header.d ar.header.cap → Prop)
    (scanned : ∀ e : HeaderExterior L p.bits,
      let ex := (positiveExteriorFieldsEquiv G args live L fixed hw size base fit width).symm ⟨p,e⟩
      ∀ code : (B ex 0).start.Prefix id, code.1=sub(0) →
        declarationInRange p.cube ∧ allowed p.cube) (z : parsed) :
    declarationInRange p.cube ∧ allowed p.cube :=
  scanned z.1 ⟨sub(0),z.2 0⟩ rfl

variable {dir : Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {pins : Pins.Layout} {middle : Memory w} {rawBase : ℕ}
    {I : Type*} [Fintype I] {host : I → Fin ar.cells} {number : I ↪ ℕ} {sizes : I → ℕ}
local_atom "rr" => dir.directory pp lp
local notation3 (prettyPrint := false) "mac(" z "," u ")" => install SparseExterior.driver n (B (key(z)) u).start.routines
local notation3 (prettyPrint := false) "fields(" z "," u ")" =>
  G.processorFields u live (key(z)).val (args u).ibase (args u).hbase (args u).starbase
local notation3 (prettyPrint := false) "Full(" z "," u ")" => Returns (withStartup pinGeometry) (pub u)
  (mac(z,u)) (reg u) (processorMemory (fields(z,u)) w)

set_option maxHeartbeats 1500000 in
/-- The actual parsed preparation supplies the scan other than the public
geometry and the emitted demand-row directory. The latter are available
before any range or capacity comparison, even on malformed broadcasts. -/
theorem parsedBroadcast_admission (z : parsed) (u : Fin (R+1))
    (writer : SlottedWriter ar dir pp lp pins (pub u) middle rawBase host number sizes)
    (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ)
    (profile : List Bool) (claims : List (List Bool)) (pad X : ℕ)
    (room : PinnedRawInput (ar:=ar) (D:=dir) (pp:=pp) (lp:=lp) (pub:=pub u) (slotted:=middle) (base:=rawBase)
      (G.transferFrame u (args u).header (args u).dst) old fresh gates outputs bitWidth off ell controls profile claims pad p.cube R X)
    (paths : (Fin (B (key(z)) u).start.guessWidth → Bool) ≃ Full(z,u))
    (spelling : ∀ rawPin, (paths rawPin).val.1.flatMap TeamRAM.Event.choices=List.ofFn rawPin)
    (ret : Full(z,u)) (digits : ret.val.1.flatMap TeamRAM.Event.choices=List.ofFn (sub(u)))
    (scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) (pub u) (mac(z,u)) ret.val.2.1 ret.val.2.2)
    (stored : scan.val.2.2=Directory.ISA.publish middle (pub u 0).val rawBase rr)
    {axes : ℕ} {Port : Type*} {bits : Port → ℕ} (N : Network axes Port bits) (cell : N.Site → Fin ar.cells)
    (recv : Fin (rr).length → Fin ar.cells)
    (placed : PublishedRowPlacement N cell recv (fun j : Fin (rr).length => rr[j.val].width) (pub u 0).val scan.val.2.2)
    (hd : 0<ar.header.d) :
    declarationInRange p.cube ∧ broadcastAllowed R X ar.header.blocks ar.b ar.K ar.h
      (meanPackedLabel N cell recv (fun j : Fin (rr).length => rr[j.val].width) (List.finRange ar.cells) ar.n ar.header.d hd)
      recv (fun j : Fin (rr).length => rr[j.val].width) p.cube := by
  let tuple := restoredParsedBootPrefix G ar id args live L fixed hw size base fit width B i p z
  have tested := BootedPinStart.joint_published_admission id (B (key(z))) tuple u writer old fresh gates outputs
    bitWidth off ell controls profile claims pad p.cube X room paths spelling ret digits scan stored N cell recv placed hd
  exact ⟨tested.2.1,tested.2.2.1⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalProjectedOwnedReplay.lean
section

/-! # Recovering the canonical writer on a returned ownership scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Tally SharedRows PackedHistoryCircuit
open BorderVNP.Cube.Scatter TeamRows Scatter.Assignment

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (wire : WireLayout (R+1) r link) (ar : CubeArena.Layout) (D : Packing.Directory.Layout)
    (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (decl : LengthDeclaration ar.n ar.header.d)
    (group : Fin ar.header.d → Fin (R+1)) (frame : ℕ) (header : List Bool) (len : header.length=wire.header)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)
local_atom "X" => HeaderExterior wire header
local_atom "entries" => List.length (D.directory pp lp)
local_atom "rows" => ar.sharedRows frame (Fin.val (Prod.fst decl)) entries
local_atom "tab" => ar.table frame (entries+ar.header.d.choose 2)
local_atom "row" => RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h decl group
local notation "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "BF" u => G.transferFrame u wire.header (dst u)

variable (pub : HeaderExterior wire header → Fin (R+1) → Arg → Word w) (mac : HeaderExterior wire header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior wire header → Fin (R+1) → Bank w) (mem : HeaderExterior wire header → Fin (R+1) → Memory w)
    (epoch : ∀ x u, Returns epochPlacement (pub x u) (mac x u) (reg x u) (mem x u))
    (published : ∀ x u, Returns Packing.Directory.ISA.program (pub x u) (mac x u)
      (epoch x u).val.2.1 (epoch x u).val.2.2)
    (endReg : HeaderExterior wire header → Fin (R+1) → Bank w) (out : HeaderExterior wire header → Fin (R+1) → Memory w)
    (events : HeaderExterior wire header → Fin (R+1) → List (TeamRAM.Event w))
    (W : ∀ x u, WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) (pub x u) (mac x u)
      (published x u).val.2.1 (published x u).val.2.2 (events x u) (endReg x u) (out x u))

variable {G wire ar D pp lp owner decl group frame header pin guess dst ib hb sb pub mac reg mem
  epoch published endReg out events W}

set_option maxHeartbeats 1200000 in
/-- Express a replay and its ownership scan at the fields of its selected native
writer. The team histories, last memory, assignment, and observed shared bits
are exactly the ones on which the caller reached the scan. -/
theorem PreparationFrame.WriterProjection.owned_replay
    {F : PreparationFrame G wire ar decl header pin pub mac reg mem}
    (picked : PreparationFrame.WriterProjection G wire ar D pp lp owner decl group frame header
      pin guess dst ib hb sb pub mac reg mem epoch published endReg out events W F)
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    {template : DiagonalTallyPacketEmit.Frame} {eid : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}
    (x : HeaderExterior wire header) (H : Fin (R+1) → TeamHistory w)
    (f : ReturnedDelivery G pin x.val wire F.dataDir F.privatePlacement F.livePlacement F.cellOwner
      F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u)))
    (tableAt : f.table=F.tab) (rowAt : f.row=F.row) (writer : SharedWriters f F.rows (F.source x))
    (sub : ∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
      (F.guess u) (H u).initial)
    {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners}
    {endRows : TeamRows.Returns (Fin (R+1)) ar w}
    (active : OwnedHandoff f F.rows (F.source x) ar decl F.group template eid count endRows)
    (seen : ObservedOwned ar decl F.group endRows owners (f.receivedRows F.rows F.group) q) :
    ∃ actual : ReturnedDelivery G pin x.val wire D pp lp owner ar.cellBank ar.cellStride H (fun u => PL u),
      actual.table=tab ∧ actual.row=row ∧ SharedWriters actual rows (fun u => readings (W x u).sharedInput) ∧
      actual.receivedRows rows group=f.receivedRows F.rows F.group ∧
      OwnedHandoff actual rows (fun u => readings (W x u).sharedInput) ar decl group template eid count endRows ∧
      ObservedOwned ar decl group endRows owners (actual.receivedRows rows group) q ∧ HEq actual f ∧
      (∀ u, Pins.SubstitutionAt (PL u) (guess u) (H u).initial) ∧
      SymbolFrame rows (readings (W x 0).sharedInput) ar.header.blocks ar.K ar.h decl group := by
  let raw := f.receivedRows F.rows F.group
  let cert (directory : Packing.Directory.Layout) (left right : ℕ → ℕ × ℕ) (cellOwner : ℕ → Fin (R+1))
      (origin stride : ℕ) (input column reference : Fin (R+1) → ℕ) (digits : Fin (R+1) → ℕ → Bool)
      (g : SharedRows.Layout) (source : Fin (R+1) → ℕ → ℕ) (allocate : Fin ar.header.d → Fin (R+1)) : Prop :=
    ∃ actual : ReturnedDelivery G pin x.val wire directory left right cellOwner origin stride H
        (fun u => G.pinLayout u (input u) (column u) (reference u)),
      actual.table=tab ∧ actual.row=row ∧ SharedWriters actual g source ∧ actual.receivedRows g allocate=raw ∧
      OwnedHandoff actual g source ar decl allocate template eid count endRows ∧
      ObservedOwned ar decl allocate endRows owners (actual.receivedRows g allocate) q ∧ HEq actual f ∧
      (∀ u, Pins.SubstitutionAt (G.pinLayout u (input u) (column u) (reference u)) (digits u) (H u).initial) ∧
      SymbolFrame g (source 0) ar.header.blocks ar.K ar.h decl allocate
  have symbols := F.frame x
  rw [picked.anchor] at symbols
  have original : cert F.dataDir F.privatePlacement F.livePlacement F.cellOwner F.origin F.stride
      F.inputBase F.columnBase F.referenceBase F.guess F.rows (F.source x) F.group :=
    ⟨f,tableAt.trans picked.table,rowAt.trans picked.slot,writer,rfl,active,seen,HEq.rfl,sub,symbols⟩
  have sourceEq : F.source x=(fun u => readings (W x u).sharedInput) := funext (picked.image x)
  rw [picked.directory,picked.privatePairs,picked.livePairs,picked.owned,picked.origin,picked.stride,
    picked.input,picked.column,picked.reference,picked.guesses,picked.shared,sourceEq,picked.groupNumber] at original
  exact original

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalProjectedReportObservation.lean
section

/-! # Report observations on the canonical writer of an actual replay -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Tally SharedRows PackedHistoryCircuit
open BorderVNP.Cube.Scatter TeamRows Scatter.Assignment SignedPrep

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (wire : WireLayout (R+1) r link) (ar : CubeArena.Layout) (D : Packing.Directory.Layout)
    (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (decl : LengthDeclaration ar.n ar.header.d)
    (group : Fin ar.header.d → Fin (R+1)) (frame : ℕ) (header : List Bool) (len : header.length=wire.header)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)
local_atom "X" => HeaderExterior wire header
local_atom "entries" => List.length (D.directory pp lp)
local_atom "rows" => ar.sharedRows frame (Fin.val (Prod.fst decl)) entries
local_atom "tab" => ar.table frame (entries+ar.header.d.choose 2)
local_atom "row" => RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h decl group
local notation "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "BF" u => G.transferFrame u wire.header (dst u)

variable (pub : HeaderExterior wire header → Fin (R+1) → Arg → Word w) (mac : HeaderExterior wire header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior wire header → Fin (R+1) → Bank w) (mem : HeaderExterior wire header → Fin (R+1) → Memory w)
    (epoch : ∀ x u, Returns epochPlacement (pub x u) (mac x u) (reg x u) (mem x u))
    (published : ∀ x u, Returns Packing.Directory.ISA.program (pub x u) (mac x u)
      (epoch x u).val.2.1 (epoch x u).val.2.2)
    (endReg : HeaderExterior wire header → Fin (R+1) → Bank w) (out : HeaderExterior wire header → Fin (R+1) → Memory w)
    (events : HeaderExterior wire header → Fin (R+1) → List (TeamRAM.Event w))
    (W : ∀ x u, WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) (pub x u) (mac x u)
      (published x u).val.2.1 (published x u).val.2.2 (events x u) (endReg x u) (out x u))

variable {G wire ar D pp lp owner decl group frame header pin guess dst ib hb sb pub mac reg mem
  epoch published endReg out events W}

variable (F : PreparationFrame G wire ar decl header pin pub mac reg mem)
    (fixed : Block (R+1))
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (template : DiagonalTallyPacketEmit.Frame) (eid : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (count : ℕ)
    (test : HeaderExterior wire header → NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners → TeamRows.Returns (Fin (R+1)) ar w → Prop)

/-- An observation on the actual matching route and the original joint return from the owner scan. -/
abbrev PreparationFrame.ObservedReportReplay : Prop :=
  ∀ operands : SharedWords ar decl, let z := F.replay fixed operands
    ∀ (H : Fin (R+1) → TeamHistory w)
      (delivery : ReturnedDelivery G pin z.1.val wire F.dataDir F.privatePlacement F.livePlacement F.cellOwner
        F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
      delivery.table=F.tab → delivery.row=F.row → SharedWriters delivery F.rows (F.source z.1) →
      (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) →
      (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
        (F.guess u) (H u).initial) → delivery.receivedRows F.rows F.group=operands.val →
      ∀ (q : Matching ar owners decl (delivery.receivedRows F.rows F.group))
        (endRows : TeamRows.Returns (Fin (R+1)) ar w),
        OwnedHandoff delivery F.rows (F.source z.1) ar decl F.group template eid count endRows →
        ObservedOwned ar decl F.group endRows owners (delivery.receivedRows F.rows F.group) q.val →
        test z.1 q.val endRows

variable {F}
local_atom "writerProjection" => PreparationFrame.WriterProjection G wire ar D pp lp owner decl group frame header
  pin guess dst ib hb sb pub mac reg mem epoch published endReg out events W F
local notation3 (prettyPrint := false) "payload(" x ")" => (fun u => readings (W x u).sharedInput)

/-- The same report observation, with the directory, registers, writer input, and symbol
frame of the physically selected writer available to its handler. -/
abbrev PreparationFrame.WriterProjection.CanonicalReportReplay (_picked : writerProjection) : Prop :=
  ∀ operands : SharedWords ar decl, let z := F.replay fixed operands
    ∀ (H : Fin (R+1) → TeamHistory w)
      (delivery : ReturnedDelivery G pin z.1.val wire D pp lp owner ar.cellBank ar.cellStride H
        (fun u => G.pinLayout u (ib u) (hb u) (sb u))),
      delivery.table=tab → delivery.row=row → SharedWriters delivery rows (payload(z.1)) →
      (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) →
      (∀ u, Pins.SubstitutionAt (G.pinLayout u (ib u) (hb u) (sb u)) (guess u) (H u).initial) →
      delivery.receivedRows rows group=operands.val →
      ∀ (q : Matching ar owners decl (delivery.receivedRows rows group))
        (endRows : TeamRows.Returns (Fin (R+1)) ar w),
        OwnedHandoff delivery rows (payload(z.1)) ar decl group template eid count endRows →
        ObservedOwned ar decl group endRows owners (delivery.receivedRows rows group) q.val →
        SymbolFrame rows ((payload(z.1)) 0) ar.header.blocks ar.K ar.h decl group →
        test z.1 q.val endRows

set_option maxHeartbeats 1800000 in
/-- Use the selected writer on precisely the original replay, matching assignment
and owner return. This single transport applies to opening, delivery and launch as
well as to the assembled report family. -/
theorem PreparationFrame.WriterProjection.observeReportReplay (picked : writerProjection)
    (checked : picked.CanonicalReportReplay fixed owners template eid count test) :
    F.ObservedReportReplay fixed owners template eid count test := by
  intro operands z H delivery tableAt rowAt writer returned substituted selected q endRows active seen
  obtain ⟨actual,tableEq,rowEq,writes,readEq,handoff,observed,_sameDelivery,pinned,symbols⟩ :=
    picked.owned_replay z.1 H delivery tableAt rowAt writer substituted active seen
  let matching : Matching ar owners decl (actual.receivedRows rows group) :=
    ⟨q.val,q.property.1,q.property.2.trans readEq.symm⟩
  exact checked operands H actual tableEq rowEq writes returned pinned (readEq.trans selected) matching
    endRows handoff observed symbols

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedReferenceCalibration.lean
section

/-! # The calibrated reference route on the common geometric cell owners -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open BorderVNP.Cube BorderVNP.Cube.Physical Tally LocalRow CubeHeaderInstall JointHeader PackedHistoryCircuit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {header : ℕ}
variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {frame : ℕ}
variable {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
variable {startReg endReg : Fin (R+1) → Bank w} {initial final : Fin (R+1) → Memory w}
variable {log : Fin (R+1) → List (TeamRAM.Event w)} {dst ib hb sb : Fin (R+1) → ℕ}
variable {guess : Fin (R+1) → ℕ → Bool}

local_atom "entries" => List.length (D.directory pp lp)
local_atom "tab" => ar.table frame (List.length (D.directory pp lp)+ar.header.d.choose 2)
local_atom "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local_atom "PF" => fun u => G.processorFields u pin ext (ib u) (hb u) (sb u)
local_atom "BF" => fun u => G.transferFrame u header (dst u)

set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

/-- At a genuine reference return, use the geometric owner function on all valid physical cells.
The calibration follows the populated directory, so its capacity and word bounds extend to
this common representation, including headers with zero-width live rows. -/
theorem signed_reference_writer_layout {α ξ : ℝ} {scale : ℕ} (fit : Diagonal.RouteTableInputs ar D α ξ scale w frame link)
    (H : ∀ u, WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) (pub u) (mac u) (startReg u) (initial u)
      (log u) (endReg u) (final u))
    (base : ∀ u,(pub u 0).val=frame)
    (pointers : ∀ u,TablePointers tab (readings (initial u)))
    (sources : ∀ u,ProfileRouteInputs ((PF) u) ((BF) u) (pub u) (guess u) (initial u))
    (inputRoom : ∀ u,((PF) u).header.length≤frame)
    (subRoom : ∀ u,frame+13 < ib u ∧ ib u+((PL) u).count ≤ ar.header.header)
    (frameFit : ∀ u, ((BF) u).Fits w (pub u 0).val)
    {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (id : I ↪ ℕ) (widths : I → ℕ)
    (slotted : Memory w) (dest : ℕ) (P : SlottedWriter ar D pp lp ((PL) 0) (pub 0) slotted dest cell id widths)
    (published : initial 0 = Packing.Directory.ISA.publish slotted (pub 0 0).val dest (D.directory pp lp))
    (processors : D.processors=r) (literal : D.literal=G.program.length+t) (sourceTeams : D.teams=R+1)
    (literalRoom : D.literal ≤ TeamScales.literal α scale) (headerRoom : (header:ℝ) ≤ r*(scale:ℝ)^(24/25:ℝ))
    (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ) (profile : List Bool)
    (claims : List (List Bool)) (pad : ℕ) (word : Broadcast ar.n ar.header.d ar.header.cap)
    (room : SignedPrep.PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub 0) (slotted:=slotted)
      (base:=dest) ((BF) 0) old fresh gates outputs bitWidth off ell controls profile claims pad word R (TeamScales.exterior ξ r scale))
    (representative : ℕ → Fin (R+1)) (groups : Fin ar.header.d → Fin (R+1))
    (valid : declarationInRange word) (selected : Memory w) {es reg}
    (label : Runs (pub 0) (mac 0) (.seq LabelIndex.directoryProgram NativeIntervals.prepare) (startReg 0) (initial 0) es reg selected) :
    let axis := Fin.ofNat (ar.n+1) (readCode (ar.n+1) word.1)
    let decl : LengthDeclaration ar.n ar.header.d := ⟨axis,fun p j => readCode (ar.header.cap+1) (word.2 p j)⟩
    let input := powerHeaderImage ar ((BF) 0).dst (readings selected)
    let wl := weightLayout ar frame axis.val
    let group := fun j : Fin ar.header.d => TeamNative.owner R (wl.weight input) j.val
    let owner := ar.receivingOwner frame axis R input
        let row := RouteRecords.combinedRow (D.directory pp lp) representative ar.header.blocks ar.K ar.h decl groups
    (∀ c : Fin ar.cells, owner c.val=representative c.val) → group=groups →
    (∀ u, ReturnedWriters ar D pp lp representative decl groups ((PL) u) (H u)) →
    ∃ L : WireLayout (R+1) r link, L.header=header ∧
      SharedRoutePrepared G pin ext L D pp lp representative ar.cellBank ar.cellStride tab row pub final dst ib hb sb guess := by
  intro axis decl input wl group owner row owners groupEq done
  have physical (u : Fin (R+1)) : ReturnedWriters ar D pp lp owner decl group ((PL) u) (H u) :=
    (done u).congr_tables rfl P.placement P.destinations (fun c hc => (owners ⟨c,hc⟩).symm) groupEq.symm
  obtain ⟨L,head,_,prepared,_⟩ := signed_calibrated_writer_layout fit H base pointers sources inputRoom subRoom frameFit cell id
    widths slotted dest P published processors literal sourceTeams literalRoom headerRoom old fresh gates outputs bitWidth
    off ell controls profile claims pad word room valid selected label physical
  let physicalRow := RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h decl group
  have eqn : physicalRow = row := RouteRecords.combinedRow_congr _ _ _ _ rfl
    (fun i => owners ⟨_,BankPlacement.populated_cell_lt P.placement P.destinations i⟩) groupEq
  dsimp only [physicalRow,row] at eqn
  refine ⟨L,head,?_⟩
  apply (SharedRoutePrepared.of_complete_schedules (wire:=L) H done room.teamArena.symm fit.teams
    (by rw [←eqn]; exact prepared.widths)
    (fit.tables pp lp).1 fit.ceiling (by rw [←eqn]; exact prepared.rowFit)
    (by rw [←eqn]; exact prepared.capacity) fit.frameBefore base pointers ?_ inputRoom subRoom
    ?_ cell id widths P.placement P.destinations P.slabs processors literal).1
  · simpa only [head] using sources
  · simpa only [head] using frameFit

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalJointCalibratedFront.lean
section

/-! # Calibrating the signed route on the joint prefix's own exterior -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Transmission RoutingISA.CompactMachine
open Routing BorderVNP.Cube Physical Tally LocalRow PackedHistoryCircuit
open private schedule_native from OAI.Computability.BorderVNP.FragmentDirectoryInputArena

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {pub : Fin (R+1) → Arg → Word w}
    {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses} {ar : CubeArena.Layout}
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (B : ∀ u, BootedPinStart SparseExterior.driver G pub reg args pin ext u)
    (a : PinStart.JointPrefix id (fun u => (B u).start))

local notation3 (prettyPrint := false) "vst(" i ")" => PinStart.visits id (fun k => (B k).start) (a i)
local notation3 (prettyPrint := false) "lib(" i ")" => install SparseExterior.driver n (B i).start.routines
local notation3 (prettyPrint := false) "sub(" i ")" => (B i).pins (a i).1
local_atom "digits" => fun i => Pins.extendGuess (a i).1
local notation3 (prettyPrint := false) "loc(" i ")" => G.pinLayout i (args i).ibase (args i).hbase (args i).starbase
local notation3 (prettyPrint := false) "cpu(" i ")" => G.processorFields i pin ext (args i).ibase (args i).hbase (args i).starbase
local notation3 (prettyPrint := false) "bf(" i ")" => G.transferFrame i (args i).header (args i).dst

variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)}
    {group : Fin ar.header.d → Fin (R+1)} (word : Broadcast ar.n ar.header.d ar.header.cap)
    {frame hdr : ℕ}
local_atom "declared" => Prod.mk (Fin.ofNat (ar.n+1) (readCode (ar.n+1) word.1))
  (fun (p : Sym2 (Fin ar.header.d)) (j : Fin (ar.n+1)) => readCode (ar.header.cap+1) (word.2 p j))
local_atom "tab" => ar.table frame ((D.directory pp lp).length+ar.header.d.choose 2)
local_atom "row" => RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h declared group

set_option maxRecDepth 5500
set_option maxHeartbeats 1500000

/-- Calibrate the wire layout from the lead team's actual publication. The other
teams use their own returned row writers at their substituted pins. The shared
route is ready on the literal visit RAM and its entire profile trace is retained. -/
theorem joint_calibrated_front
    (epoch : ∀ u, Returns epochPlacement (pub u) (lib(u)) (sub(u)).val.2.1 (sub(u)).val.2.2)
    (published : ∀ u, Returns Packing.Directory.ISA.program (pub u) (lib(u))
      (epoch u).val.2.1 (epoch u).val.2.2)
    (empty : ∀ u, (epoch u).val.1.flatMap TeamRAM.Event.choices=[])
    {atWriter : Fin (R+1) → Bank w × Memory w}
    (scanState : ∀ u, atWriter u=(published u).val.2)
    (W : ∀ u, SignedPrep.HeaderWriterReceipt ar D pp lp owner declared group (loc(u)) (bf(u))
      (pub u) (lib(u)) (atWriter u).1 (atWriter u).2)
    {α ξ : ℝ} (fit : Diagonal.RouteTableInputs ar D α ξ n w frame link)
    (base : ∀ u, (pub u 0).val=frame) (headers : ∀ u, (args u).header=hdr)
    (pointers : ∀ u, TablePointers tab (readings (published u).val.2.2))
    (sources : ∀ u, ProfileRouteInputs (cpu(u)) (bf(u)) (pub u) (Pins.extendGuess (a u).1) (published u).val.2.2)
    (inputSize : ∀ u, (cpu(u)).header.length=(pub u 0).val)
    (subRoom : ∀ u, frame+13<(args u).ibase ∧ (args u).ibase+(loc(u)).count≤ar.header.header)
    (frameFit : ∀ u, (bf(u)).Fits w (pub u 0).val)
    {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {key : I ↪ ℕ} {widths : I → ℕ}
    {mid : Memory w} {raw : ℕ} (writer : SlottedWriter ar D pp lp (loc(0)) (pub 0) mid raw cell key widths)
    (atRaw : (published 0).val.2.2=Packing.Directory.ISA.publish mid (pub 0 0).val raw (D.directory pp lp))
    (processors : D.processors=r) (literal : D.literal=G.program.length+t) (teams : D.teams=R+1)
    (literalRoom : D.literal≤TeamScales.literal α n) (headerRoom : (hdr:ℝ)≤r*(n:ℝ)^(24/25:ℝ))
    (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ) (profile : List Bool)
    (claims : List (List Bool)) (pad : ℕ)
    (room : SignedPrep.PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub 0) (slotted:=mid) (base:=raw)
      (bf(0)) old fresh gates outputs bitWidth off ell controls profile claims pad word R (TeamScales.exterior ξ r n))
    (valid : declarationInRange word) :
    ∃ wire : WireLayout (R+1) r link, wire.header=hdr ∧
      SharedRoutePrepared G pin ext wire D pp lp owner ar.cellBank ar.cellStride tab row pub
        (fun u => (vst(u)).profile.val.2.2)
        (fun u => (args u).dst) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) digits ∧
      ∀ u, (vst(u)).profile.val.2=((W u).endReg,(W u).out) ∧
        (vst(u)).profile.val.1=(epoch u).val.1++((published u).val.1++(W u).events) := by
  have scan := funext scanState
  subst atWriter
  let label := (W 0).labeling
  obtain ⟨wire,head,prepared⟩ := signed_reference_writer_layout (G:=G) (pin:=pin) (ext:=ext) (header:=hdr)
    (ib:=fun u => (args u).ibase) (hb:=fun u => (args u).hbase) (sb:=fun u => (args u).starbase)
    (dst:=fun u => (args u).dst) (guess:=digits) fit (fun u => (W u).history) base pointers
    (fun u => headers u ▸ sources u) (fun u => ((inputSize u).trans (base u)).le) subRoom
    (fun u => headers u ▸ frameFit u) cell key widths mid raw writer atRaw processors literal teams literalRoom
    headerRoom old fresh gates outputs bitWidth off ell controls profile claims pad word (headers 0 ▸ room) owner group
    valid label.val.2.2 label.property (fun c => by rw [←base 0]; exact (W 0).owners c)
    (by funext j; rw [←base 0]; exact (W 0).groups j) (fun u => (W u).done)
  have same (u : Fin (R+1)) := SignedPrep.return_eq_of_empty (pub u) (lib(u)) (schedule_native ..)
    (SignedPrep.returnedSchedule (epoch u) (published u) (W u).history) (vst(u)).profile
    (SignedPrep.returnedSchedule_empty (epoch u) (published u) (W u).history (empty u))
  have states (u : Fin (R+1)) : (vst(u)).profile.val.2=((W u).endReg,(W u).out) :=
    congrArg (fun p => p.val.2) (same u).symm
  have ram := funext fun u => congrArg Prod.snd (states u)
  refine ⟨wire,head,ram ▸ prepared,fun u => ⟨states u,?_⟩⟩
  exact congrArg (fun p => p.val.1) (same u).symm

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalJointCalibratedClocks.lean
section

/-! # The two front clock windows of a joint return on its calibrated wire -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Transmission RoutingISA.CompactMachine
open Routing BorderVNP.Cube Physical Tally LocalRow PackedHistoryCircuit
open ScheduleClock

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {pub : Fin (R+1) → Arg → Word w}
    {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses} {ar : CubeArena.Layout}
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (B : ∀ u, BootedPinStart SparseExterior.driver G pub reg args pin ext u)
    (a : PinStart.JointPrefix id (fun u => (B u).start))

local notation3 (prettyPrint := false) "lib(" i ")" => install SparseExterior.driver n (B i).start.routines
local notation3 (prettyPrint := false) "sub(" i ")" => (B i).pins (a i).1
local notation3 (prettyPrint := false) "loc(" i ")" => G.pinLayout i (args i).ibase (args i).hbase (args i).starbase
local notation3 (prettyPrint := false) "cpu(" i ")" => G.processorFields i pin ext (args i).ibase (args i).hbase (args i).starbase
local notation3 (prettyPrint := false) "bf(" i ")" => G.transferFrame i (args i).header (args i).dst

variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    (word : Broadcast ar.n ar.header.d ar.header.cap)
    {frame hdr : ℕ}
local_atom "declared" => Prod.mk (Fin.ofNat (ar.n+1) (readCode (ar.n+1) word.1))
  (fun (p : Sym2 (Fin ar.header.d)) (j : Fin (ar.n+1)) => readCode (ar.header.cap+1) (word.2 p j))
local_atom "tab" => ar.table frame ((D.directory pp lp).length+ar.header.d.choose 2)
variable (label : Fin ar.cells → Label (ar.n+1) ar.header.d) (recv : Fin (D.directory pp lp).length → Fin ar.cells)
local_atom "amount" => fun i : Fin (D.directory pp lp).length => (D.directory pp lp)[i.val].width
local_atom "groups" => fun j : Fin ar.header.d => TeamNative.owner R
  (declarationWeight ar.header.blocks ar.b ar.K ar.h declared label recv amount) j.val
local_atom "owners" => fun c : ℕ => if h:c<ar.cells then (groups) (label ⟨c,h⟩ (declared).1) else 0

set_option maxRecDepth 5500
set_option maxHeartbeats 1500000

/-- The admitted geometric labels of this prefix determine its route, and
each team's actual writer at its scanned directory pays the same two front
windows. A single calibrated wire serves the entire tuple. -/
theorem joint_calibrated_clocks
    (epoch : ∀ u, Returns epochPlacement (pub u) (lib(u)) (sub(u)).val.2.1 (sub(u)).val.2.2)
    (published : ∀ u, Returns Packing.Directory.ISA.program (pub u) (lib(u))
      (epoch u).val.2.1 (epoch u).val.2.2)
    (empty : ∀ u, (epoch u).val.1.flatMap TeamRAM.Event.choices=[])
    {atWriter : Fin (R+1) → Bank w × Memory w}
    (scanState : ∀ u, atWriter u=(published u).val.2)
    (W : ∀ u, SignedPrep.HeaderWriterReceipt ar D pp lp owners declared groups (loc(u)) (bf(u))
      (pub u) (lib(u)) (atWriter u).1 (atWriter u).2)
    {α ξ : ℝ} (fit : Diagonal.RouteTableInputs ar D α ξ n w frame link)
    (base : ∀ u, (pub u 0).val=frame) (headers : ∀ u, (args u).header=hdr)
    (pointers : ∀ u, TablePointers tab (readings (published u).val.2.2))
    (sources : ∀ u, ProfileRouteInputs (cpu(u)) (bf(u)) (pub u) (Pins.extendGuess (a u).1) (published u).val.2.2)
    (inputSize : ∀ u, (cpu(u)).header.length=(pub u 0).val)
    (subRoom : ∀ u, frame+13<(args u).ibase ∧ (args u).ibase+(loc(u)).count≤ar.header.header)
    (frameFit : ∀ u, (bf(u)).Fits w (pub u 0).val)
    {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {key : I ↪ ℕ} {widths : I → ℕ}
    {mid : Memory w} {raw : ℕ} (writer : SlottedWriter ar D pp lp (loc(0)) (pub 0) mid raw cell key widths)
    (atRaw : (published 0).val.2.2=Packing.Directory.ISA.publish mid (pub 0 0).val raw (D.directory pp lp))
    (processors : D.processors=r) (literal : D.literal=G.program.length+t) (teams : D.teams=R+1)
    (literalRoom : D.literal≤TeamScales.literal α n) (headerRoom : (hdr:ℝ)≤r*(n:ℝ)^(24/25:ℝ))
    (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ) (profile : List Bool)
    (claims : List (List Bool)) (pad : ℕ)
    (room : SignedPrep.PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub 0) (slotted:=mid) (base:=raw)
      (bf(0)) old fresh gates outputs bitWidth off ell controls profile claims pad word R (TeamScales.exterior ξ r n))
    (valid : declarationInRange word)
    (allowed : broadcastAllowed R (TeamScales.exterior ξ r n) ar.header.blocks ar.b ar.K ar.h label recv amount word)
    (hosts : ∀ i,(recv i).val=(D.directory pp lp)[i.val].cell)
    (pos : 0<D.processors) (two : D.fields≤2) (block : 0<D.block)
    (budget : PhaseCharges) (count geometry : ℕ) (bound : CoreAt α ξ n)
    (coreRoom : 2048*(TeamScales.exterior ξ r n+(R+1+1)^3+(tab).count+r+1)≤budget.core)
    (beforeRoom : ∀ u, geometry+beforeDirectory (R+1) D.sites D.entries+
      rawScheduleTicks ar frame (args u).dst (declared).1.val R (D.directory pp lp).length
        (readings (atWriter u).2)≤budget.before) :
    ∀ u, ProfileClock (ar:=ar) id B a u hdr count geometry (deliveryScanTicks D.entries (R+1) D.sites)
      (atWriter u) budget := by
  obtain ⟨wire,head,ready,_⟩ := joint_calibrated_front id B a word epoch published empty scanState W fit
    base headers pointers sources inputSize subRoom frameFit writer atRaw processors literal teams literalRoom
    headerRoom old fresh gates outputs bitWidth off ell controls profile claims pad room valid
  intro u
  exact profileClock_of_writer (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (frame:=frame) (label:=label) (recv:=recv)
    (decl:=declared) (α:=α) (ξ:=ξ) (published:=atWriter u) id B a u ready head (fit.physicalLink.trans (by rw [room.teamArena]))
    allowed.2 hosts processors literal literalRoom pos writer.fields two block (headers u ▸ W u)
    rfl budget count geometry bound coreRoom (beforeRoom u)

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end
