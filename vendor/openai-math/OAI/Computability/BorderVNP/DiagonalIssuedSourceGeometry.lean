-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalIssuedJointCharge
import OAI.Computability.BorderVNP.DiagonalScheduledEmissionOwners
import OAI.Computability.BorderVNP.FiniteEvaluatorSignedPublicEntries
import OAI.Computability.BorderVNP.PackedSparseArgumentControls
import OAI.Computability.BorderVNP.RoutingISASignedPrepReportDirectory
import OAI.Computability.BorderVNP.DiagonalSignedDictionaryRoom
import OAI.Computability.BorderVNP.DiagonalPinnedIssuedReportFrame
import OAI.Computability.BorderVNP.DiagonalScheduledReportAllocation
import OAI.Computability.BorderVNP.CubeRouteCompletedPreparation
import OAI.Computability.BorderVNP.DiagonalReportEmissionOwners
import OAI.Computability.BorderVNP.DiagonalBareTupleReportCut
import OAI.Computability.BorderVNP.DiagonalSignedIssuedReportBodies
import OAI.Computability.BorderVNP.DiagonalChargedPostProjection
import OAI.Computability.BorderVNP.DiagonalJointCalibratedClocks
import OAI.Computability.BorderVNP.DiagonalJointPublishedPinWriter
import OAI.Computability.BorderVNP.CubeScatterReturnedPaddingFamily
import OAI.Computability.BorderVNP.DiagonalSourceReportVisitWords

set_option Elab.async true

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalScheduledVisitFinish.lean
section

/-! # Source-sized finish of the actual signed native visits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM FiniteEvaluator Evaluator DiagonalTallyAllocation DiagonalTallyCellReports
open DiagonalTallyRAM DiagonalTallyMaterialize BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Physical
open BorderVNP.Cube.Padding.Banks TeamContraction.ProcessorSlots TeamContraction.JointHeader
open TeamContraction.JointHeader.PositiveFields Evaluator.ScheduleClock Crossing
open TeamScales CellPacketGeometry
open scoped Classical
open private tape_map from OAI.Computability.BorderVNP.DiagonalCanonicalReportDirectory
set_option quotPrecheck false

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    (a : Layout) {R : ℕ} (teamCount : a.cube.teams=R+1) (team : Fin a.cube.teams)
    (offsets ctl live ports : ℕ) (owner : Fin a.cube.header.d → ℕ) (demand : ℕ)
    (A : Data a.cube.n a.cube.header.d a.cube.header.blocks a.cube.b a.cube.h a.cube.K a.cube.s)
    (V : SignedPrep.Visits a.id pub mac s m)
    {Site E I Operand P : Type} [Fintype P] [Fintype Operand] {description p d B : ℕ}
    {decl : LengthDeclaration a.cube.n a.cube.header.d} {label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d}
    {recv : Operand → Fin a.cube.cells} {incoming : Operand → ℕ} {assigned : ℕ → ℕ}
local_atom "parts" => (argumentVisitsEquiv pub mac V.reports.val.2.1 V.reports.val.2.2).symm V.arguments
local_atom "X" => gadgetLookup a pub owner team.val demand A
local_atom "head" => (pub 0).val
local_atom "ctrl" => a.controlRows team.val head offsets ctl live ports
variable (src : SparseCallInput pub ((argumentVisitsEquiv pub mac V.reports.val.2.1 V.reports.val.2.2).symm V.arguments).2.1.val.2.2)
    {f : FragmentRows.Layout} {routed : ℕ → ℕ}
    (S : SparseReportSources Site E I P a.cube decl label recv incoming assigned team.val description p d
      a.cube.teams a.p.parameters B src f routed (a.controlRows team.val (pub 0).val offsets ctl live ports)
      (readings ((argumentVisitsEquiv pub mac V.reports.val.2.1 V.reports.val.2.2).symm V.arguments).1.val.2.2))
local_atom "rs" => S.reportRows (team := Fin.cast teamCount team)
local_atom "L" => S.layout
local_atom "weights" => LocalRow.weightLayout a.cube head A.axis.val
local_atom "teams" => LocalRow.teamLayout a.cube R

set_option maxHeartbeats 2100000 in
/-- At any supported return the physical ID scan and both actual sparse report
loops fit their selected phase charges. All counts are derived from the
same concrete task source and the original checked group-owner table. -/
theorem physicalPost_on_scheduled_visits {q : ReportCursor} {banks : CellBanks.Layout} {initialMem : ℕ → ℕ}
    (scheduled : GroupWeights.ScheduleResult weights teams initialMem assigned)
    (image : GroupWeights.PhysicalImage weights initialMem a.cube.header.blocks a.cube.b a.cube.K a.cube.h
      decl label recv incoming) (stored : ∀ i : Fin a.cube.header.d, owner i = assigned ((teams).owners+i.val))
    (X₀ : ℕ) (positive : 0<a.cube.h*a.cube.b) (alphabet : 0<a.cube.header.d)
    (pass : (TeamBudget.Layout.mk (R+1) X₀ (teams).totals).Passes assigned)
    (seed : PreparedReportInput pub V.controls.val.2.2 rs q description)
    (alloc : ReportAllocation a.before a.after banks (L) rs q)
    (deck : CubePacket.WordPrepared X a.id pub V.owned.val.2.2)
    (H : OpenSuffix.Inputs) (openPlace : OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2))
    (openReady : OpenSuffix.Ready H head (readings V.owned.val.2.2) w)
    (packet : A.packetBase=a.cube.header.packetBase)
    (start : banks.bankStart=a.cube.cellBank) (count : banks.cells=a.cube.cells) (stride : banks.stride=a.cube.cellStride)
    (zero : (L).zeroAddr=a.cube.stop) (wpos : 0<w) (dim : (L).parameters+(L).gadgets≤2^w) (width : (L).countWidth≤w)
    (source : ∀ c∈rs, ∀ b∈c.bundles, ∀ p∈b.positions, p.parameter<2^w ∧ p.place<w)
    (sortedLo : head+112≤(ctrl).sorted) (sortedHi : (ctrl).sorted+(ctrl).padded≤a.cube.header.packetBase)
    (ctlLo : head+112≤ctl) (ctlHi : ctl+37≤a.cube.header.packetBase)
    {u v k : ℕ} (place : a.SparsePlacement head ctl)
    (fit : (FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)).Fits w (readings V.reports.val.2.2))
    (pointer : readings V.reports.val.2.2 (head+92)=ctl)
    (controls : ∀ j : Fin 37, readings V.reports.val.2.2 (ctl+j.val)=a.controls j.val)
    (nc : (FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)).host.count=a.cube.cables)
    (nr : readings V.reports.val.2.2 (head+9)≤a.cube.maxRows) (cc : readings V.reports.val.2.2 (head+11)=a.cube.cells)
    (space : a.endAddress w u v k<2^w)
    (production : ProducedRoster a ctrl (readings (parts).1.val.2.2) S.places S.geometry S.extra src)
    {reserve axes groups hdrCap subt : ℕ} (startup : StartupArena)
    (fields : PositiveFields reserve axes groups hdrCap a.cube.teams a.dim subt)
    (initial : HeaderSeed a fields pub (rawAddress startup reserve axes groups hdrCap) team.val V.arguments.val.2.2)
    (headEq : head=startup.frame) (layout : (L).parameters=a.p.parameters ∧ (L).gadgets=a.p.report.gadgets)
    (vertices : (X).frame.count ≤ a.p.report.vertices)
    (digits : argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s ≤ a.p.report.cubeWidth)
    (ids : ∀ i,a.id (((X).visits i).entry demand)<(L).gadgets)
    (header : startup.header=PositiveFields.width reserve axes groups hdrCap a.cube.teams a.dim subt)
    (position : startup.next≤a.cube.header.header) (teamFit : a.cube.teams<2^w) (subtWidth : subt≤w)
    (call : Returns callOwnedCells pub mac V.arguments.val.2.1 V.arguments.val.2.2)
    (z : Returns (finishExpansion signedOccurrences) pub mac call.val.2.1 call.val.2.2)
    {batch length logPower readerTicks : ℕ} {α ξ : ℝ}
    (windows : a.FinishWindows batch w p d B X₀
      ⌈publicWork (a.cube.n+1) α batch length a.cube.teams⌉₊
      ⌈localWork (a.cube.n+1) logPower α ξ batch length a.cube.teams⌉₊ readerTicks) :
    let P₀ := ⌈publicWork (a.cube.n+1) α batch length a.cube.teams⌉₊
    let L₀ := ⌈localWork (a.cube.n+1) logPower α ξ batch length a.cube.teams⌉₊
    let W := argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
    let F := cubeCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s W
    let H₀ := TeamRowClock.physicalCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
    Nonempty (PinStart.PhysicalPost (d:=a.dim) (width:=subt) team a P₀ L₀ F H₀
      pub mac call.val.2.1 call.val.2.2 z) := by
  intro P₀ L₀ W F H₀
  let units := (a.cube.header.d^(a.cube.n+1))^2+X₀+1
  let powers := a.cube.teams*(a.p.parameters*B)
  obtain ⟨_,_,_,_,clock⟩ := finish_on_supported_visits a team offsets ctl live ports owner demand A V
    seed alloc deck H openPlace openReady packet start count stride zero wpos dim width source sortedLo sortedHi ctlLo ctlHi
    place fit pointer controls nc nr cc space S.places S.geometry S.extra ⟨src,production⟩ startup fields initial
    headEq layout vertices digits ids header position teamFit subtWidth call z
  have measured := S.finish_sizes (team:=Fin.cast teamCount team)
  let bits := (reportReturnEquiv seed mac V.controls.val.2.1).symm V.reports
  let tape := fun i => if h : i<(reportBits rs).length then bits ⟨i,h⟩ else false
  have same : teamWeighted (cellsOfTape rs bits)=teamWeighted rs := by
    change ((tapeCells tape 0 rs).map _).sum=_
    rw [tape_map tape (fun c => weightedCopies c.bundles) (fun c j => by simp [ReportCell.withTape,weightedCopies]) rs 0]
    rfl
  have nvisit := gadgetLookup_visited_le a pub owner R (Fin.cast teamCount team) demand A initialMem assigned
    scheduled image stored X₀ positive alphabet pass
  exact (clock (2^p+2^d) powers units (by simpa only [cellsOfTape,tapeCells_length] using measured.1)
    (same.le.trans measured.2) (Nat.succ_pos _)
    (nvisit.trans (Nat.mul_le_mul_left _ (Nat.le_succ _)))).2 P₀ L₀ windows.sorts windows.powers windows.units

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalJointScheduledPost.lean
section

/-! # The actual owned lookup, header and sampled scanner in a joint private return -/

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
    (active : JointPrefix a.id U) (teamCount : a.cube.teams=R+1) (teamSlot : Fin (R+1))
    (offsets ctl live ports : ℕ)
local_atom "asTeam" => Fin.cast teamCount.symm teamSlot
local_atom "pub" => (U teamSlot).pub
local_atom "mac" => install SparseExterior.driver n (U teamSlot).routines
local_atom "V" => visits a.id U (active teamSlot)

variable {r t pins link inner : ℕ} {Edge : Type} {G : Wiring R r t pins link inner n Edge}
    {pin : Fin pins → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {placeOwner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {hist : Fin (R+1) → TeamHistory w} {locations : Fin (R+1) → Pins.Layout}
    {f₀ : ReturnedDelivery G pin ext wire D pp lp placeOwner origin stride hist locations}
    {g : SharedRows.Layout} {beforeOwned : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    {decl : LengthDeclaration a.cube.n a.cube.header.d} {group : Fin a.cube.header.d → Fin (R+1)}
    {owners : (Packet a.cube.n a.cube.header.d a.cube.header.blocks → Selector a.cube.n a.cube.K a.cube.h) →
      Fin a.cube.header.d → Fin (R+1)} {template : DiagonalTallyPacketEmit.Frame} {rowCount : ℕ}
    (writers : SharedWriters f₀ g beforeOwned)
    (symbols : SymbolFrame g (beforeOwned anchor) a.cube.header.blocks a.cube.K a.cube.h decl group)
    (handoff : OwnedHandoff f₀ g beforeOwned a.cube decl group template a.id rowCount (visitedOwnedScans (ar:=a.cube) (fun i => visits a.id U (active i))))
    {route : NativeAssignments.Routed (b := a.cube.b) (s := a.cube.s) owners}
    (receipt : ObservedOwned a.cube decl group (visitedOwnedScans (ar:=a.cube) (fun i => visits a.id U (active i))) owners (f₀.receivedRows g group) route)
    (demand : ℕ)
local_atom "owner" => Fin.valEmbedding ∘ owners route.1
local_atom "A" => bankData route.2 a.cube.header.packetBase a.cube.singleBank
local_atom "X" => gadgetLookup a pub owner teamSlot.val demand A
local_atom "head" => (pub 0).val
local_atom "ctrl" => a.controlRows teamSlot.val head offsets ctl live ports
local_atom "parts" => (argumentVisitsEquiv pub mac (V).reports.val.2.1 (V).reports.val.2.2).symm (V).arguments
variable {Site E I Operand P : Type} [Fintype P] [Fintype Operand] {description p d B : ℕ}
    {label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d}
    {recv : Operand → Fin a.cube.cells} {incoming : Operand → ℕ} {assigned : ℕ → ℕ}
    (src : SparseCallInput ((U teamSlot).pub) (sparseMemory a.id U (active teamSlot)))
    {f : FragmentRows.Layout} {routed : ℕ → ℕ}
    (S : SparseReportSources Site E I P a.cube decl label recv incoming assigned teamSlot.val description p d
      a.cube.teams a.p.parameters B src f routed (a.controlRows teamSlot.val ((U teamSlot).pub 0).val offsets ctl live ports)
      (readings ((argumentVisitsEquiv (U teamSlot).pub (install SparseExterior.driver n (U teamSlot).routines)
        (visits a.id U (active teamSlot)).reports.val.2.1 (visits a.id U (active teamSlot)).reports.val.2.2).symm
        (visits a.id U (active teamSlot)).arguments).1.val.2.2))
local_atom "rs" => S.reportRows (team := teamSlot)
local_atom "L" => S.layout
local_atom "weights" => LocalRow.weightLayout a.cube head (A).axis.val
local_atom "teams" => LocalRow.teamLayout a.cube R

variable {bundles b : ℕ} (bundleOwner : Fin bundles → Fin a.cube.cells)
    (bundleHeader : Fin bundles → Packing.BottomReports.BundleHeader)
local_atom "H" => a.openInputs teamSlot.val head offsets ctl live ports bundles b bundleOwner bundleHeader

include teamCount writers symbols handoff receipt in
/-- The original public writer and owned scan supply the gadget words. The
same sampled-source allocation, protected header and real argument return
then give a bounded private finish for every later successful team return. -/
theorem post_on_received_joint_prefix {q : ReportCursor} (axis : Fin (a.cube.n+1)) {initialMem : ℕ → ℕ}
    (scheduled : GroupWeights.ScheduleResult weights teams initialMem assigned)
    (image : GroupWeights.PhysicalImage weights initialMem a.cube.header.blocks a.cube.b a.cube.K a.cube.h
      decl label recv incoming) (stored : ∀ i : Fin a.cube.header.d, owner i = assigned ((teams).owners+i.val))
    (X₀ : ℕ) (positive : 0<a.cube.h*a.cube.b) (alphabet : 0<a.cube.header.d)
    (pass : (TeamBudget.Layout.mk (R+1) X₀ (teams).totals).Passes assigned)
    (original : List (ReportCell L))
    (seed : PreparedReportInput pub (V).controls.val.2.2 original q description)
    (same : eraseReportBits original=eraseReportBits rs)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter head ctl axis) (L) original q)
    (pointers : LookupPointers (a.lookupFrame (X).frame.count) a.after.ids head (beforeOwned teamSlot))
    (openPlace : OpenSuffix.Placement H a.cube a.before head (readings (V).owned.val.2.2))
    (openReady : OpenSuffix.Ready H head (readings (V).owned.val.2.2) w)
    (zero : (L).zeroAddr=a.cube.stop) (width : (L).countWidth≤w)
    (source : ∀ c∈original, ∀ b∈c.bundles, ∀ p∈b.positions, p.parameter<2^w ∧ p.place<w)
    (fit : (FragmentRows.Layout.fromFrame head (readings (V).reports.val.2.2)).Fits w (readings (V).reports.val.2.2))
    (pointer : readings (V).reports.val.2.2 (head+92)=ctl)
    (controls : ∀ j : Fin 37, readings (V).reports.val.2.2 (ctl+j.val)=a.controls j.val)
    (nc : (FragmentRows.Layout.fromFrame head (readings (V).reports.val.2.2)).host.count=a.cube.cables)
    (nr : readings (V).reports.val.2.2 (head+9)≤a.cube.maxRows) (cc : readings (V).reports.val.2.2 (head+11)=a.cube.cells)
    (production : ProducedRoster a ctrl (readings (parts).1.val.2.2) S.places S.geometry S.extra src)
    {reserve axes groups hdrCap subt u v k : ℕ} (startup : StartupArena)
    (addresses : a.FinishAddresses startup ctl reserve axes groups hdrCap subt w u v k)
    (fields : PositiveFields reserve axes groups hdrCap a.cube.teams a.dim subt)
    (initial : HeaderSeed a fields pub (rawAddress startup reserve axes groups hdrCap) teamSlot.val (V).owned.val.2.2)
    (headEq : head=startup.frame) (layout : (L).parameters=a.p.parameters ∧ (L).gadgets=a.p.report.gadgets)
    {boot : Memory w} {entries indices : ℕ}
    (readerAtOwned : ReaderKept startup entries indices boot ((U teamSlot).pins (active teamSlot).1).val.2.2 (V).owned.val.2.2)
    (readerCopied : entries*w≤ startup.copied) (readerIndices : indices≤ startup.count)
    {batch length logPower readerTicks : ℕ} {α ξ : ℝ}
    (windows : a.FinishWindows batch w p d B X₀
      ⌈publicWork (a.cube.n+1) α batch length (R+1)⌉₊
      ⌈localWork (a.cube.n+1) logPower α ξ batch length (R+1)⌉₊ readerTicks) :
    let P₀ := ⌈publicWork (a.cube.n+1) α batch length (R+1)⌉₊
    let L₀ := ⌈localWork (a.cube.n+1) logPower α ξ batch length (R+1)⌉₊
    let F := cubeCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
      (argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s)
    let H₀ := TeamRowClock.physicalCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
    ReaderKept startup entries indices boot ((U teamSlot).pins (active teamSlot).1).val.2.2 (active teamSlot).2.val.2.2 ∧
    ∀ (call : Returns callOwnedCells pub mac (active teamSlot).2.val.2.1 (active teamSlot).2.val.2.2)
      (z : Returns (finishExpansion signedOccurrences) pub mac call.val.2.1 call.val.2.2),
    Nonempty (PinStart.PhysicalPost (d:=a.dim) (width:=subt) teamSlot a P₀ L₀ F H₀
      pub mac call.val.2.1 call.val.2.2 z) := by
  intro P₀ L₀ F H₀
  have place : a.SparsePlacement head ctl := headEq.symm ▸ addresses.place
  have dim : (L).parameters+(L).gadgets≤2^w := by
    rw [layout.1,layout.2]
    exact addresses.reportDim.le
  have vertices : (X).frame.count ≤ a.p.report.vertices :=
    (CubeAllocation.team_count a.cube (A).axis owner teamSlot.val).trans_eq addresses.vertices
  have idsRoom : a.after.packed ≤ 2^w := by
    apply le_trans _ addresses.endFit.le
    dsimp only [Layout.endAddress,Layout.entry,DiagonalResidueRAM.gateBase,Layout.valuation,Layout.tallyBits,
      AfterTasks.localBase,AfterTasks.fresh,AfterTasks.descriptors,AfterTasks.refs]
    omega
  have captured := writers.returned_gadget_lookup a symbols handoff receipt teamSlot demand pointers idsRoom vertices addresses.digitsFit.le
  have prepared := seed.of_same same
  have allocated := alloc.of_same same
  have kept := keptToCalls_on_visits bundleOwner bundleHeader startup V axis openPlace openReady prepared allocated
    place fit pointer controls nc nr cc addresses.endFit addresses.position addresses.controlAbove addresses.geometryAbove S.places S.geometry S.extra src production
  rw [SignedPrep.visitsEquiv_outState] at kept
  have copied := kept.headerSeed fields headEq addresses.headerSize initial
  constructor
  · rw [visits_state a.id U (active teamSlot)]
    have atFrame : KeptToCalls startup startup.frame (V).owned.val.2.2 (V).arguments.val.2.2 := headEq ▸ kept
    exact atFrame.reader readerAtOwned readerCopied readerIndices
  intro call z
  let called := callAtArguments a.id U (active teamSlot) call
  have nativeWindows : a.FinishWindows batch w p d B X₀
      ⌈publicWork (a.cube.n+1) α batch length a.cube.teams⌉₊
      ⌈localWork (a.cube.n+1) logPower α ξ batch length a.cube.teams⌉₊ readerTicks := by
    simpa only [teamCount] using windows
  have finish := physicalPost_on_scheduled_visits (logPower:=logPower) a teamCount asTeam offsets ctl live ports owner demand A V src S
    scheduled image stored X₀ positive alphabet pass prepared allocated captured H openPlace openReady rfl rfl rfl rfl
    zero addresses.wordPos dim width (report_positions_of_same same source) place.primary addresses.sortedHi place.beforeControl addresses.ctlHi place fit pointer controls nc nr cc addresses.endFit production
    startup fields copied headEq layout vertices addresses.digitsFit.le (fun i => (addresses.idFit _).trans_eq layout.2.symm) addresses.headerSize addresses.position
    addresses.teamsFit addresses.widthFit called z nativeWindows
  have actual : Nonempty (PhysicalPost (d:=a.dim) (width:=subt) teamSlot a
      ⌈publicWork (a.cube.n+1) α batch length a.cube.teams⌉₊
      ⌈localWork (a.cube.n+1) logPower α ξ batch length a.cube.teams⌉₊ F H₀
      pub mac call.val.2.1 call.val.2.2 z) :=
    finish.map (fun record => record.reindex teamCount rfl rfl)
  simpa only [P₀,L₀,F,H₀,teamCount] using actual

include teamCount writers symbols handoff receipt in
/-- Join the actually submitted sparse source and original allocation to
the same elected team schedule. The native scanner may have returned any
tape at this prefix. Each team supplies its own physical source readback. -/
theorem post_on_launched_joint_prefix {q : ReportCursor} (axis : Fin (a.cube.n+1)) {initialMem : ℕ → ℕ}
    (scheduled : GroupWeights.ScheduleResult (LocalRow.weightLayout a.cube head decl.1.val) teams initialMem assigned)
    (image : GroupWeights.PhysicalImage (LocalRow.weightLayout a.cube head decl.1.val) initialMem a.cube.header.blocks a.cube.b a.cube.K a.cube.h
      decl label recv incoming) (selected : owners route.1 =
        greedyOwner (blocks:=a.cube.header.blocks) (K:=a.cube.K) (h:=a.cube.h) R a.cube.b a.cube.s label recv incoming route.1)
    (X₀ : ℕ) (positive : 0<a.cube.h*a.cube.b) (alphabet : 0<a.cube.header.d)
    (pass : (TeamBudget.Layout.mk (R+1) X₀ (teams).totals).Passes assigned)
    {physicalLayout : ReportLayout} {atCell : Fin a.cube.cells → ReportCell physicalLayout}
    {original sampled : List (ReportCell physicalLayout)} {sites : ℕ → CellPacket.Placed Site}
    {geometry : ℕ → ℕ} {extra : ℕ → List CellSparse.Record} {submitted : ℕ → SparseExterior.Owned}
    (readback : S.LocalReadback (team:=teamSlot) geometry sites extra submitted atCell original sampled)
    (seeded : PreparedReportInput pub (V).controls.val.2.2 rs q description)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter head ctl axis) physicalLayout original q)
    (pointers : LookupPointers (a.lookupFrame (X).frame.count) a.after.ids head (beforeOwned teamSlot))
    (openPlace : OpenSuffix.Placement H a.cube a.before head (readings (V).owned.val.2.2))
    (openReady : OpenSuffix.Ready H head (readings (V).owned.val.2.2) w)
    (zero : physicalLayout.zeroAddr=a.cube.stop) (width : physicalLayout.countWidth≤w)
    (source : ∀ c∈original, ∀ b∈c.bundles, ∀ p∈b.positions, p.parameter<2^w ∧ p.place<w)
    (reported : IssuedReportFrame a pub (V).reports.val.2.2 offsets ctl (D.directory pp lp).length)
    (directoryRoom : (D.directory pp lp).length ≤ a.cube.maxRows)
    (production : ProducedRoster a ctrl (readings (parts).1.val.2.2) sites geometry extra src)
    {reserve axes groups hdrCap subt u v k : ℕ} (startup : StartupArena)
    (addresses : a.FinishAddresses startup ctl reserve axes groups hdrCap subt w u v k)
    (fields : PositiveFields reserve axes groups hdrCap a.cube.teams a.dim subt)
    (initial : HeaderSeed a fields pub (rawAddress startup reserve axes groups hdrCap) teamSlot.val (V).owned.val.2.2)
    (headEq : head=startup.frame) (layout : physicalLayout.parameters=a.p.parameters ∧ physicalLayout.gadgets=a.p.report.gadgets)
    {boot : Memory w} {entries indices : ℕ}
    (readerAtOwned : ReaderKept startup entries indices boot ((U teamSlot).pins (active teamSlot).1).val.2.2 (V).owned.val.2.2)
    (readerCopied : entries*w≤ startup.copied) (readerIndices : indices≤ startup.count)
    {batch length logPower readerTicks : ℕ} {α ξ : ℝ}
    (windows : a.FinishWindows batch w p d B X₀
      ⌈publicWork (a.cube.n+1) α batch length (R+1)⌉₊
      ⌈localWork (a.cube.n+1) logPower α ξ batch length (R+1)⌉₊ readerTicks) :
    let P₀ := ⌈publicWork (a.cube.n+1) α batch length (R+1)⌉₊
    let L₀ := ⌈localWork (a.cube.n+1) logPower α ξ batch length (R+1)⌉₊
    let F := cubeCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
      (argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s)
    let H₀ := TeamRowClock.physicalCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
    ReaderKept startup entries indices boot ((U teamSlot).pins (active teamSlot).1).val.2.2 (active teamSlot).2.val.2.2 ∧
    ∀ (call : Returns callOwnedCells pub mac (active teamSlot).2.val.2.1 (active teamSlot).2.val.2.2)
      (z : Returns (finishExpansion signedOccurrences) pub mac call.val.2.1 call.val.2.2),
    Nonempty (PinStart.PhysicalPost (d:=a.dim) (width:=subt) teamSlot a P₀ L₀ F H₀
      pub mac call.val.2.1 call.val.2.2 z) := by
  obtain ⟨fr,_,compacted,_,cells,cables,_,words,sparse⟩ := reported
  obtain ⟨fit,pointer,controls,nc,nr,cc⟩ := fr.postReportWords a compacted cells cables words sparse directoryRoom
  have layoutEq := readback.layoutEq
  subst physicalLayout
  have same : eraseReportBits original=eraseReportBits rs := eq_of_heq readback.same
  have originalSeed := seeded.of_same same.symm
  have production' : ProducedRoster a ctrl (readings (parts).1.val.2.2) S.places S.geometry S.extra src := by
    rw [readback.placedEq,readback.geometryEq,readback.extraEq]
    exact production
  have declaration : Routed.trueDeclaration a.cube.b a.cube.s route.1=decl := receipt.observed.1
  have valid : passesLengths a.cube.b a.cube.s route.1 decl :=
    (passesLengths_iff ..).mpr declaration.symm
  have localAxis : (A).axis=decl.1 := congrArg Prod.fst declaration
  have stored (i : Fin a.cube.header.d) : owner i=assigned ((teams).owners+i.val) := by
    change (owners route.1 i).val=_
    rw [selected]
    exact (greedyOwner_stored scheduled route.1 valid label recv incoming image i).symm
  have elected : GroupWeights.ScheduleResult weights teams initialMem assigned := by rw [localAxis]; exact scheduled
  have physical : GroupWeights.PhysicalImage weights initialMem a.cube.header.blocks a.cube.b a.cube.K a.cube.h
      decl label recv incoming := by rw [localAxis]; exact image
  exact post_on_received_joint_prefix a U active teamCount teamSlot offsets ctl live ports writers symbols handoff receipt
    demand src S bundleOwner bundleHeader axis elected physical stored X₀ positive alphabet pass original originalSeed same
    alloc pointers openPlace openReady zero width source fit pointer controls nc nr cc production' startup addresses fields
    initial headEq layout readerAtOwned readerCopied readerIndices windows

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalIssuedSourcePost.lean
section

/-! # The joint raw prefix's issued argument, complete post and retained reader -/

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
    (active : JointPrefix a.id U) (teamCount : a.cube.teams=R+1) (teamSlot : Fin (R+1))
    (offsets ctl live ports : ℕ)
local_atom "asTeam" => Fin.cast teamCount.symm teamSlot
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

local_atom "owner" => Fin.valEmbedding ∘ owners route.1
local_atom "A" => bankData route.2 a.cube.header.packetBase a.cube.singleBank
local_atom "ctrl" => a.controlRows teamSlot.val ((pub 0).val) offsets ctl live ports
local_atom "parts" => (argumentVisitsEquiv pub mac (V).reports.val.2.1 (V).reports.val.2.2).symm (V).arguments
local_atom "weights" => LocalRow.weightLayout a.cube (pub 0).val decl.1.val
local_atom "teams" => LocalRow.teamLayout a.cube R

variable {Site E I Operand P : Type} [Fintype P] [Fintype Operand] {description wp wd bits : ℕ}
    {label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d}
    {recv : Operand → Fin a.cube.cells} {incoming : Operand → ℕ} {routed : ℕ → ℕ} {f : FragmentRows.Layout}
    {bundles b : ℕ} (bundleOwner : Fin bundles → Fin a.cube.cells)
    (bundleHeader : Fin bundles → Packing.BottomReports.BundleHeader)
local_atom "H" => a.openInputs teamSlot.val (pub 0).val offsets ctl live ports bundles b bundleOwner bundleHeader

include teamCount atOwned in
/-- Eliminate the one physical launch at this joint prefix only once. Its
elected RAM, sparse source, proposed rows and prepared submitted scanner work
remain tied together all the way to the argument and post-call clocks. -/
theorem post_on_issued_sources {q : ReportCursor} (axis : Fin (a.cube.n+1))
    (selected : owners route.1 = greedyOwner (blocks:=a.cube.header.blocks) (K:=a.cube.K) (h:=a.cube.h)
      R a.cube.b a.cube.s label recv incoming route.1)
    (outside : ℕ) (positive : 0<a.cube.h*a.cube.b) (alphabet : 0<a.cube.header.d)
    {physicalLayout : ReportLayout} {atCell : Fin a.cube.cells → ReportCell physicalLayout}
    {original sampled : List (ReportCell physicalLayout)} {emitted : ℕ → CellPacket.Placed Site} {geometry : ℕ → ℕ}
    {extra : ℕ → List CellSparse.Record} {submitted : ℕ → SparseExterior.Owned}
    (argumentBudget : ℕ) {emissionMemory : Memory w} (nativeEmission : emissionMemory=(parts).1.val.2.2)
    (issued : ∃ (profile assigned : ℕ → ℕ) (native : SparseSource a.id U (active teamSlot))
      (S : SparseReportSources Site E I P a.cube decl label recv incoming assigned teamSlot.val description wp wd
        a.cube.teams a.p.parameters bits native.source f routed ctrl (readings emissionMemory)),
      GroupWeights.ScheduleResult weights teams profile assigned ∧
      GroupWeights.PhysicalImage weights profile a.cube.header.blocks a.cube.b a.cube.K a.cube.h decl label recv incoming ∧
      (TeamBudget.Layout.mk (R+1) outside (teams).totals).Passes assigned ∧
      ProducedRoster a ctrl (readings emissionMemory) S.places S.geometry S.extra native.source ∧
      PreparedReportInput pub (V).controls.val.2.2 (S.reportRows (team:=teamSlot)) q description ∧
      S.LocalReadback (team:=teamSlot) geometry emitted extra submitted atCell original sampled ∧
      traceCost (afterRoute a.id U (active teamSlot)).val.1+
        privateDirectoryTicks pub (afterRoute a.id U (active teamSlot)).val.2.2 ≤ argumentBudget)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter (pub 0).val ctl axis) physicalLayout original q)
    (demand : ℕ)
    (pointers : ∀ i, LookupPointers (a.lookupFrame i) a.after.ids (pub 0).val (F.source seen teamSlot))
    (openPlace : OpenSuffix.Placement H a.cube a.before (pub 0).val (readings (V).owned.val.2.2))
    (openReady : OpenSuffix.Ready H (pub 0).val (readings (V).owned.val.2.2) w)
    (zero : physicalLayout.zeroAddr=a.cube.stop) (width : physicalLayout.countWidth≤w)
    (marked : ∀ c∈original, ∀ b∈c.bundles, ∀ p∈b.positions, p.parameter<2^w ∧ p.place<w)
    (reported : IssuedReportFrame a pub (V).reports.val.2.2 offsets ctl (F.dataDir.directory F.privatePlacement F.livePlacement).length)
    (directoryRoom : (F.dataDir.directory F.privatePlacement F.livePlacement).length ≤ a.cube.maxRows)
    {reserve axes groups cap subt u v k : ℕ} (startup : StartupArena)
    (addresses : a.FinishAddresses startup ctl reserve axes groups cap subt w u v k)
    (fields : PositiveFields reserve axes groups cap a.cube.teams a.dim subt)
    (headEq : (pub 0).val=startup.frame)
    (layout : physicalLayout.parameters=a.p.parameters ∧ physicalLayout.gadgets=a.p.report.gadgets)
    {boot : Memory w} {entries indices : ℕ}
    (protectedBanks : ReaderKept startup entries indices boot ((U teamSlot).pins (active teamSlot).1).val.2.2
      (V).owned.val.2.2 ∧ HeaderSeed a fields pub (rawAddress startup reserve axes groups cap) teamSlot.val (V).owned.val.2.2)
    (readerCopied : entries*w≤ startup.copied) (readerIndices : indices≤ startup.count)
    {batch length logPower readerTicks : ℕ} {α ξ : ℝ}
    (windows : a.FinishWindows batch w wp wd bits outside
      ⌈publicWork (a.cube.n+1) α batch length (R+1)⌉₊
      ⌈localWork (a.cube.n+1) logPower α ξ batch length (R+1)⌉₊ readerTicks) :
    let publicCost := ⌈publicWork (a.cube.n+1) α batch length (R+1)⌉₊
    let localCost := ⌈localWork (a.cube.n+1) logPower α ξ batch length (R+1)⌉₊
    let gateCost := cubeCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
      (argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s)
    let rowCost := TeamRowClock.physicalCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
    traceCost (afterRoute a.id U (active teamSlot)).val.1+
      privateDirectoryTicks pub (afterRoute a.id U (active teamSlot)).val.2.2 ≤ argumentBudget ∧
      ReaderKept startup entries indices boot ((U teamSlot).pins (active teamSlot).1).val.2.2 (active teamSlot).2.val.2.2 ∧
        ∀ (call : Returns callOwnedCells pub mac (active teamSlot).2.val.2.1 (active teamSlot).2.val.2.2)
          (z : Returns (finishExpansion signedOccurrences) pub mac call.val.2.1 call.val.2.2),
        Nonempty (PinStart.PhysicalPost (d:=a.dim) (width:=subt) teamSlot a publicCost localCost gateCost rowCost
          pub mac call.val.2.1 call.val.2.2 z) := by
  subst emissionMemory
  intro publicCost localCost gateCost rowCost
  obtain ⟨_,_,writer,_,owned,observed⟩ := atOwned
  obtain ⟨profile,assigned,native,S,schedule,image,pass,production,seed,readback,charge⟩ := issued
  have produced : ProducedRoster a ctrl (readings (parts).1.val.2.2) emitted geometry extra native.source := by
    rw [←readback.placedEq,←readback.geometryEq,←readback.extraEq]
    exact production
  refine ⟨charge,?_⟩
  exact post_on_launched_joint_prefix a U active teamCount teamSlot offsets ctl live ports writer (F.frame seen)
    owned observed demand native.source S bundleOwner bundleHeader axis schedule image selected outside positive
    alphabet pass readback seed alloc (pointers _) openPlace openReady zero width marked reported directoryRoom produced
    startup addresses fields protectedBanks.2 headEq layout protectedBanks.1 readerCopied readerIndices windows

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalIssuedPrefixPhysicalPost.lean
section

/-! # Passing the native issued report and published election to the actual post-call bound -/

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
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) {agent : Fin (teams+1)} (p : (U agent).Prefix a.id)

local_atom "pub" => (U agent).pub
local_atom "frame" => ((U agent).pub 0).val
local_atom "mac" => CompactMachine.install SparseExterior.driver n (U agent).routines
local_atom "v" => PinStart.visits a.id U p
local_atom "orig" => (v).reports.val.2.2
local_atom "buf" => (v).controls.val.2.2
local_atom "stages" => (argumentVisitsEquiv pub mac (v).reports.val.2.1 orig).symm (v).arguments
local_atom "f" => FragmentRows.Layout.fromFrame frame (readings orig)

variable {fit : (FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits a.id U p).reports.val.2.2)).Fits w
      (readings (PinStart.visits a.id U p).reports.val.2.2)}
    {cells : a.fragments.cells=(FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits a.id U p).reports.val.2.2)).cells}
    (e : SparseEmission a (FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits a.id U p).reports.val.2.2))
      (PinStart.visits a.id U p).reports.val.2.2 fit cells)
    {offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool} (dir : Packing.Directory.Layout)
set_option quotPrecheck false
local_atom "R" => a.controlRows agent.val frame offsets ctl live ports
local_atom "raw" => readings e.output
local_atom "num" => (R).before raw (R).cells
local_atom "idx" => globalCell (R).toLayout raw
variable (patch : SparsePatch (w:=w) (Fin dir.entries) (a.controlRows agent.val ((U agent).pub 0).val offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((a.controlRows agent.val ((U agent).pub 0).val offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
      SparseCell a (FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits a.id U p).reports.val.2.2))
        (PinStart.visits a.id U p).reports.val.2.2 data i.val)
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
variable (seed : PreparedReportInput ((U agent).pub) (PinStart.visits a.id U p).controls.val.2.2
    (sourceCells L home payload agent.val ((a.controlRows agent.val ((U agent).pub 0).val offsets ctl live ports).owner
      (readings e.output)) eb supply privateWidth digits) q dir.description)
local_atom "tape" => seed.returnedTape (v).reports
local_atom "position" => returnedTapePosition R raw baseReports
local_atom "atReported" => fun c : ℕ => (baseRow c).withTape tape (position c)
local_atom "sample" => fun c : Fin a.cube.cells => (atReported) c.val
local_atom "actualReports" => ((assignedReportReturnEquiv seed mac (v).controls.val.2.1).symm (v).reports).val
local_atom "physOwner" => greedyOwner teams a.cube.b a.cube.s label recv incoming

open RoutingISA.Transmission TeamContraction.ProcessorSlots TeamContraction.JointHeader
open Diagonal.Layout Routing DiagonalTallyPacketEmit TeamScales BorderVNP.Cube.Tally
set_option maxHeartbeats 3300000
set_option maxRecDepth 7500

variable {r t d link inner : ℕ} {Edge : Type} {G : Wiring teams r t d link inner n Edge} {col : Fin d → Bool}
  {wire : WireLayout (teams+1) r link} {common : List Bool}
  {publicAt : HeaderExterior wire common → Fin (teams+1) → Arg → Word w}
  {macroAt : HeaderExterior wire common → Fin (teams+1) → TeamOpcode.Macros w 8}
  {regsAt : HeaderExterior wire common → Fin (teams+1) → Bank w}
  {memAt : HeaderExterior wire common → Fin (teams+1) → Memory w}
  (F : PreparationFrame G wire a.cube D common col publicAt macroAt regsAt memAt)
  (origin : HeaderExterior wire common) (ext : Exterior teams r link → Bool)
  {proto : DiagonalTallyPacketEmit.Frame} {amount : ℕ}
  (route : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) (greedyOwner teams a.cube.b a.cube.s label recv incoming))
  (active : PinStart.JointPrefix a.id U)
  (owned : F.ReturnedOwnershipAt a origin ext proto amount route (PinStart.ownedVisits (ar:=a.cube) U active))

include owned in
/-- The submitted argument and the native post-call executions share the same
original grouped source, in the order in which the local scanner actually
issued it. No check of a proposed report or subtotal is needed before its
post-call clock is charged. -/
theorem obtained_issued_post (thisPrefix : p=active agent)
    {X budget : ℕ} (issued : SparseEmission.IssuedReportData (E:=E) (I:=I) (P:=P) (wp:=wp) (wd:=wd)
      (copies:=a.cube.teams) (H:=a.p.parameters) (B:=B) a a.id U p e dir patch row D label recv incoming
      L home payload eb supply privateWidth digits seed)
    (published : PinStart.PublishedArgumentWindow a a.id U p D label recv incoming X dir.description wp wd
      a.cube.teams a.p.parameters B f R raw budget)
    (banked : e.output=(stages).1.val.2.2)
    (physicalLayout : L=reportLayout a.before a.after frame ctl a.p.parameters a.p.siteWidth a.p.bodyCap a.cube.stop)
    (directory : F.dataDir=dir)
    (marked : ∀ x∈baseReports, ∀ y∈x.bundles, ∀ z∈y.positions, z.parameter<2^w ∧ z.place<w)
    (reported : IssuedReportFrame a pub (v).reports.val.2.2 offsets ctl (F.dataDir.directory F.privatePlacement F.livePlacement).length)
    {reserve axes groups cap query guesses gates indexWidth parameters scalars : ℕ} (startup : StartupArena)
    (fields : PositiveFields reserve axes groups cap a.cube.teams a.dim w)
    (headEq : frame=startup.frame) (demand : ℕ)
    {boot : Memory w}
    (sourceWords : (ReaderKept startup (6+3*gates+query) indexWidth boot ((U agent).pins p.1).val.2.2 (v).owned.val.2.2 ∧
       SignedTaskArena.HeaderSeed a fields pub (SignedTaskArena.rawAddress startup reserve axes groups cap) agent.val
         (v).owned.val.2.2) ∧ ∀ count, LookupPointers (a.lookupFrame count) a.after.ids frame (F.source origin agent))
    {batch length logPower readerTicks : ℕ} {α ξ : ℝ}
    (sf : a.DeployedFeasiblePost startup dir ctl reserve axes groups cap w query guesses gates indexWidth batch wp wd B X
      ⌈publicWork (a.cube.n+1) α batch length (teams+1)⌉₊
      ⌈localWork (a.cube.n+1) logPower α ξ batch length (teams+1)⌉₊ readerTicks (teams+1) parameters scalars) :
    let P₀ := ⌈publicWork (a.cube.n+1) α batch length (teams+1)⌉₊
    let L₀ := ⌈localWork (a.cube.n+1) logPower α ξ batch length (teams+1)⌉₊
    let F₀ := cubeCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
      (argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s)
    let H₀ := TeamRowClock.physicalCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
    traceCost (PinStart.afterRoute a.id U p).val.1+privateDirectoryTicks pub (PinStart.afterRoute a.id U p).val.2.2≤budget ∧
      ReaderKept startup (6+3*gates+query) indexWidth boot ((U agent).pins p.1).val.2.2 p.2.val.2.2 ∧
      ∀ (call : Returns callOwnedCells pub mac p.2.val.2.1 p.2.val.2.2)
        (run : Returns (finishExpansion signedOccurrences) pub mac call.val.2.1 call.val.2.2),
        Nonempty (PinStart.PhysicalPost (d:=parameters+scalars) (width:=w) agent a P₀ L₀ F₀ H₀ pub mac call.val.2.1 call.val.2.2 run) := by
  subst p
  let reached := PinStart.issued_argument_on_pinned_prefix a a.id U (active agent) e dir patch row D
    label recv incoming L home payload eb supply privateWidth digits seed issued published
  have numbers : L.zeroAddr=a.cube.stop ∧ L.countWidth=w ∧ L.parameters=a.p.parameters ∧ L.gadgets=a.p.report.gadgets := by
    rw [physicalLayout]
    exact sf.report frame
  have directoryRoom : (F.dataDir.directory F.privatePlacement F.livePlacement).length ≤ a.cube.maxRows := by
    rw [directory]
    exact (Nat.le_add_right _ _).trans (sf.directories _ _)
  obtain ⟨argCost,protectedWords,finish⟩ := PinStart.post_on_issued_sources a U active sf.teamCount agent offsets ctl live ports F origin ext route owned
    home issued.header D.1 rfl X sf.positive sf.alphabet budget banked reached issued.allocation demand sourceWords.2
    issued.place issued.ready numbers.1 numbers.2.1.le marked reported directoryRoom startup sf.addresses fields headEq numbers.2.2
    sourceWords.1 sf.readerCopied sf.readerIndices sf.windows
  exact ⟨argCost,protectedWords,fun call run => (finish call run).map (fun paid => paid.reindex rfl sf.dimension rfl)⟩

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalDeployedIssuedPrefixPost.lean
section

/-! # The native frozen publication and its original tuple's pre-call and post-call clocks -/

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

variable {fit : (FragmentRows.Layout.fromFrame (((fun i => (nodes i).start) agent).pub 0).val (readings (PinStart.visits a.id (fun i => (nodes i).start) (active agent)).reports.val.2.2)).Fits w
      (readings (PinStart.visits a.id (fun i => (nodes i).start) (active agent)).reports.val.2.2)}
    {cells : a.fragments.cells=(FragmentRows.Layout.fromFrame (((fun i => (nodes i).start) agent).pub 0).val (readings (PinStart.visits a.id (fun i => (nodes i).start) (active agent)).reports.val.2.2)).cells}
    (e : SparseEmission a (FragmentRows.Layout.fromFrame (((fun i => (nodes i).start) agent).pub 0).val (readings (PinStart.visits a.id (fun i => (nodes i).start) (active agent)).reports.val.2.2))
      (PinStart.visits a.id (fun i => (nodes i).start) (active agent)).reports.val.2.2 fit cells)
    {offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool} (dir : Packing.Directory.Layout)
set_option quotPrecheck false
local_atom "R" => a.controlRows agent.val frame offsets ctl live ports
local_atom "raw" => readings e.output
local_atom "num" => (R).before raw (R).cells
local_atom "idx" => globalCell (R).toLayout raw
variable (patch : SparsePatch (w:=w) (Fin dir.entries) (a.controlRows agent.val (((fun i => (nodes i).start) agent).pub 0).val offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((a.controlRows agent.val (((fun i => (nodes i).start) agent).pub 0).val offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
      SparseCell a (FragmentRows.Layout.fromFrame (((fun i => (nodes i).start) agent).pub 0).val (readings (PinStart.visits a.id (fun i => (nodes i).start) (active agent)).reports.val.2.2))
        (PinStart.visits a.id (fun i => (nodes i).start) (active agent)).reports.val.2.2 data i.val)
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
variable (seed : PreparedReportInput (((fun i => (nodes i).start) agent).pub) (PinStart.visits a.id (fun i => (nodes i).start) (active agent)).controls.val.2.2
    (sourceCells L home payload agent.val ((a.controlRows agent.val (((fun i => (nodes i).start) agent).pub 0).val offsets ctl live ports).owner
      (readings e.output)) eb supply privateWidth digits) q dir.description)
local_atom "tape" => seed.returnedTape (v).reports
local_atom "position" => returnedTapePosition R raw baseReports
local_atom "atReported" => fun c : ℕ => (baseRow c).withTape tape (position c)
local_atom "sample" => fun c : Fin a.cube.cells => (atReported) c.val
local_atom "actualReports" => ((assignedReportReturnEquiv seed mac (v).controls.val.2.1).symm (v).reports).val
local_atom "physOwner" => greedyOwner teams a.cube.b a.cube.s label recv incoming

open RoutingISA.Transmission TeamContraction.ProcessorSlots TeamContraction.JointHeader
open PackedHistoryCircuit RoutingISA.CompactMachine Diagonal.Layout Routing DiagonalTallyPacketEmit TeamScales BorderVNP.Cube.Tally
set_option maxHeartbeats 3300000
set_option maxRecDepth 7500

variable {wire : WireLayout (teams+1) r₀ link} {common : List Bool}
  {publicAt : HeaderExterior wire common → Fin (teams+1) → Arg → Word w}
  {macroAt : HeaderExterior wire common → Fin (teams+1) → TeamOpcode.Macros w 8}
  {regsAt : HeaderExterior wire common → Fin (teams+1) → Bank w}
  {memAt : HeaderExterior wire common → Fin (teams+1) → Memory w}
  (F : PreparationFrame G wire a.cube D common col publicAt macroAt regsAt memAt)
  (origin : HeaderExterior wire common)
  {proto : DiagonalTallyPacketEmit.Frame} {amount : ℕ}
  (route : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) (greedyOwner teams a.cube.b a.cube.s label recv incoming))
  (owned : F.ReturnedOwnershipAt a origin ext proto amount route (PinStart.ownedVisits (ar:=a.cube) (fun i => (nodes i).start) active))

include owned in
/-- The submitted argument and the native post-call executions share the same
original grouped source, in the order in which the local scanner actually
issued it. No check of a proposed report or subtotal is needed before its
post-call clock is charged. -/
theorem obtained_published_post
    {X budget : ℕ} (issued : SparseEmission.IssuedReportData (E:=E) (I:=I) (P:=P) (wp:=wp) (wd:=wd)
      (copies:=a.cube.teams) (H:=a.p.parameters) (B:=B) a a.id (fun i => (nodes i).start) (active agent) e dir patch row D label recv incoming
      L home payload eb supply privateWidth digits seed)
    (published : PinStart.PublishedArgumentWindow a a.id (fun i => (nodes i).start) (active agent) D label recv incoming X dir.description wp wd
      a.cube.teams a.p.parameters B f R raw budget)
    (banked : e.output=(stages).1.val.2.2)
    (physicalLayout : L=reportLayout a.before a.after frame ctl a.p.parameters a.p.siteWidth a.p.bodyCap a.cube.stop)
    (directory : F.dataDir=dir)
    (marked : ∀ x∈baseReports, ∀ y∈x.bundles, ∀ z∈y.positions, z.parameter<2^w ∧ z.place<w)
    (reported : IssuedReportFrame a pub (v).reports.val.2.2 offsets ctl (F.dataDir.directory F.privatePlacement F.livePlacement).length)
    {reserve axes groups cap query guesses gates indexWidth parameters scalars : ℕ} (startup : StartupArena)
    (fields : PositiveFields reserve axes groups cap a.cube.teams a.dim w)
    (headEq : frame=startup.frame) (demand : ℕ)
    {batch length logPower readerTicks : ℕ} {α ξ : ℝ}
    (sf : a.DeployedFeasiblePost startup dir ctl reserve axes groups cap w query guesses gates indexWidth batch wp wd B X
      ⌈publicWork (a.cube.n+1) α batch length (teams+1)⌉₊
      ⌈localWork (a.cube.n+1) logPower α ξ batch length (teams+1)⌉₊ readerTicks (teams+1) parameters scalars)
    (dest : ℕ) (read : BootedPinStart.PublishedSourceReadback a nodes active agent startup fields dest
      (6+3*gates+query) indexWidth)
    (index₀ : Fin startup.teams) (slot : ℕ) (reference : ReferencePacket w pinBits) (copy : BroadcastFrame)
    (advice : AdviceLayout) (residentFields : Pins.ProcessorFields (startup.operands index₀ slot reference).layout)
    (copyHeader : List Bool)
    (sameLayout : (startup.operands index₀ slot reference).layout =
      G.pinLayout agent (args agent).ibase (args agent).hbase (args agent).starbase)
    {geo : Memory w}
    (resident : BootResidence (F:=residentFields) startup index₀ slot reference copy advice (pubs agent)
      (install SparseExterior.driver n (nodes agent).start.routines)
      copyHeader (processorMemory (G.processorFields agent col ext (args agent).ibase (args agent).hbase (args agent).starbase) w)
      (regs agent) (active agent).1 geo)
    (gap : ℕ)
    {netDim portCount : ℕ} {Port : Type} [Fintype Port] {portWidth : Port → ℕ} (network : Network netDim Port portWidth)
    (cell : network.Site → Fin a.cube.cells) (edgeID : network.Edge ↪ Fin a.cube.cables)
    (portID : Port ↪ Fin portCount) (originalSite : Fin F.dataDir.entries → network.Site)
    (nativePorts : (Fin F.dataDir.teams × Fin F.dataDir.sites) ↪ Port) (preRegs : Bank w) (usedPin profCost : ℕ)
    (sources : PublishedPin a F.dataDir network cell edgeID portID originalSite nativePorts startup index₀ slot reference dest gap copy copyHeader
      residentFields (pubs agent) mac (active agent).1 ((nodes agent).pins (active agent).1).val.2.1 ((nodes agent).pins (active agent).1).val.2.2 preRegs geo usedPin profCost)
    (epoch : Returns epochPlacement (pubs agent) mac ((nodes agent).pins (active agent).1).val.2.1 ((nodes agent).pins (active agent).1).val.2.2)
    (issuedDir : Returns Packing.Directory.ISA.program (pubs agent) mac epoch.val.2.1 epoch.val.2.2)
    {writerReg writerEnd : Bank w} {after : Memory w} {es : List (TeamRAM.Event w)}
    (writer : WriterHistory a.cube.n (Tally.selectorWidth a.cube.n a.cube.K a.cube.h) (pubs agent) mac writerReg
      issuedDir.val.2.2 es writerEnd after)
    (written : ReturnedWriters a.cube F.dataDir F.privatePlacement F.livePlacement F.cellOwner D F.group
      (G.pinLayout agent (F.inputBase agent) (F.columnBase agent) (F.referenceBase agent)) writer)
    (source : F.source origin agent=readings writer.sharedInput)
    (base : Fin 81 → Word w) (packetOrigin cables cellCount rawBase who subtotal fresh areaSlots gateCount outputs width off ell : ℕ)
    (literal : reference.extension=signedProfileExtension a base F.dataDir packetOrigin cables cellCount rawBase who subtotal
      fresh areaSlots gateCount outputs width off ell) :
    let P₀ := ⌈publicWork (a.cube.n+1) α batch length (teams+1)⌉₊
    let L₀ := ⌈localWork (a.cube.n+1) logPower α ξ batch length (teams+1)⌉₊
    let F₀ := cubeCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
      (argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s)
    let H₀ := TeamRowClock.physicalCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
    PinStart.ChargedPost a.id (fun i => (nodes i).start) budget a startup (6+3*gates+query)
      indexWidth (parameters+scalars) w P₀ L₀ F₀ H₀ active agent := by
  have room : a.after.packed ≤ 2^w := by
    apply le_trans _ sf.addresses.endFit.le
    dsimp only [SignedTaskArena.Layout.endAddress,SignedTaskArena.Layout.entry,DiagonalResidueRAM.gateBase,
      SignedTaskArena.Layout.valuation,SignedTaskArena.Layout.tallyBits,DiagonalTallyAllocation.AfterTasks.localBase,
      DiagonalTallyAllocation.AfterTasks.fresh,DiagonalTallyAllocation.AfterTasks.descriptors,DiagonalTallyAllocation.AfterTasks.refs]
    omega
  have lower : frame+112 ≤ a.cube.header.header := by
    rw [headEq]
    apply Nat.le_trans _ sf.addresses.position
    dsimp only [StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]
    omega
  have words := PreparationFrame.ReturnedOwnershipAt.postInputs a nodes active agent F origin owned startup fields dest
    (6+3*gates+query) indexWidth read index₀ slot reference copy advice residentFields copyHeader sameLayout resident gap
    network cell edgeID portID originalSite nativePorts preRegs usedPin profCost sources epoch issuedDir writer written source
    base packetOrigin cables cellCount rawBase who subtotal fresh areaSlots gateCount outputs width off ell literal room lower
  exact obtained_issued_post a (fun i => (nodes i).start) (active agent) e dir patch row D label recv incoming L home
    payload eb supply privateWidth digits seed F origin ext route active owned rfl issued published banked physicalLayout
    directory marked reported startup fields headEq demand words sf

include owned in
/-- Read the issued report frame on the original recovered writer, including
its native row count. The same prepared report tape then supplies the complete
post. The published extension is the one installed at the signed directory. -/
theorem obtained_writer_post
    {X budget : ℕ} (issued : SparseEmission.IssuedReportData (E:=E) (I:=I) (P:=P) (wp:=wp) (wd:=wd)
      (copies:=a.cube.teams) (H:=a.p.parameters) (B:=B) a a.id (fun i => (nodes i).start) (active agent) e dir patch row D label recv incoming
      L home payload eb supply privateWidth digits seed)
    (published : PinStart.PublishedArgumentWindow a a.id (fun i => (nodes i).start) (active agent) D label recv incoming X dir.description wp wd
      a.cube.teams a.p.parameters B f R raw budget)
    (banked : e.output=(stages).1.val.2.2)
    (physicalLayout : L=reportLayout a.before a.after frame ctl a.p.parameters a.p.siteWidth a.p.bodyCap a.cube.stop)
    (directory : F.dataDir=dir)
    (marked : ∀ x∈baseReports, ∀ y∈x.bundles, ∀ z∈y.positions, z.parameter<2^w ∧ z.place<w)
    (geometry : FragmentRows.SparseGeometry a f offsets ctl)
    (controls : ∀ i : Fin 37, readings orig (ctl+i.val)=a.controls i.val)
    {reserve axes groups cap query guesses gates indexWidth parameters scalars : ℕ} (startup : StartupArena)
    (fields : PositiveFields reserve axes groups cap a.cube.teams a.dim w)
    (headEq : frame=startup.frame) (demand : ℕ)
    {batch length logPower readerTicks : ℕ} {α ξ : ℝ}
    (sf : a.DeployedFeasiblePost startup dir ctl reserve axes groups cap w query guesses gates indexWidth batch wp wd B X
      ⌈publicWork (a.cube.n+1) α batch length (teams+1)⌉₊
      ⌈localWork (a.cube.n+1) logPower α ξ batch length (teams+1)⌉₊ readerTicks (teams+1) parameters scalars)
    (dest : ℕ) (read : BootedPinStart.PublishedSourceReadback a nodes active agent startup fields dest
      (6+3*gates+query) indexWidth)
    (index₀ : Fin startup.teams) (slot : ℕ) (reference : ReferencePacket w pinBits) (copy : BroadcastFrame)
    (advice : AdviceLayout) (residentFields : Pins.ProcessorFields (startup.operands index₀ slot reference).layout)
    (copyHeader : List Bool)
    (sameLayout : (startup.operands index₀ slot reference).layout =
      G.pinLayout agent (args agent).ibase (args agent).hbase (args agent).starbase)
    {geo : Memory w}
    (resident : BootResidence (F:=residentFields) startup index₀ slot reference copy advice (pubs agent)
      (install SparseExterior.driver n (nodes agent).start.routines)
      copyHeader (processorMemory (G.processorFields agent col ext (args agent).ibase (args agent).hbase (args agent).starbase) w)
      (regs agent) (active agent).1 geo)
    (gap : ℕ)
    {netDim portCount : ℕ} {Port : Type} [Fintype Port] {portWidth : Port → ℕ} (network : Network netDim Port portWidth)
    (cell : network.Site → Fin a.cube.cells) (edgeID : network.Edge ↪ Fin a.cube.cables)
    (portID : Port ↪ Fin portCount) (originalSite : Fin F.dataDir.entries → network.Site)
    (nativePorts : (Fin F.dataDir.teams × Fin F.dataDir.sites) ↪ Port) (preRegs : Bank w) (usedPin profCost : ℕ)
    (sources : PublishedPin a F.dataDir network cell edgeID portID originalSite nativePorts startup index₀ slot reference dest gap copy copyHeader
      residentFields (pubs agent) mac (active agent).1 ((nodes agent).pins (active agent).1).val.2.1 ((nodes agent).pins (active agent).1).val.2.2 preRegs geo usedPin profCost)
    (epoch : Returns epochPlacement (pubs agent) mac ((nodes agent).pins (active agent).1).val.2.1 ((nodes agent).pins (active agent).1).val.2.2)
    (issuedDir : Returns Packing.Directory.ISA.program (pubs agent) mac epoch.val.2.1 epoch.val.2.2)
    {writerReg writerEnd : Bank w} {after : Memory w} {es : List (TeamRAM.Event w)}
    (writer : WriterHistory a.cube.n (Tally.selectorWidth a.cube.n a.cube.K a.cube.h) (pubs agent) mac writerReg
      issuedDir.val.2.2 es writerEnd after)
    (written : ReturnedWriters a.cube F.dataDir F.privatePlacement F.livePlacement F.cellOwner D F.group
      (G.pinLayout agent (F.inputBase agent) (F.columnBase agent) (F.referenceBase agent)) writer)
    (source : F.source origin agent=readings writer.sharedInput)
    (base : Fin 81 → Word w) (packetOrigin cables cellCount rawBase who subtotal fresh areaSlots gateCount outputs width off ell : ℕ)
    (literal : reference.extension=signedProfileExtension a base dir packetOrigin cables cellCount rawBase who subtotal
      fresh areaSlots gateCount outputs width off ell) :
    let P₀ := ⌈publicWork (a.cube.n+1) α batch length (teams+1)⌉₊
    let L₀ := ⌈localWork (a.cube.n+1) logPower α ξ batch length (teams+1)⌉₊
    let F₀ := cubeCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
      (argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s)
    let H₀ := TeamRowClock.physicalCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
    PinStart.ChargedPost a.id (fun i => (nodes i).start) budget a startup (6+3*gates+query)
      indexWidth (parameters+scalars) w P₀ L₀ F₀ H₀ active agent := by
  have counted := PinStart.issued_writer_report_frame a (fun i => (nodes i).start) active agent offsets ctl live ports
    F origin ext route owned writer written source e startup sf.addresses headEq geometry controls home issued.header
    issued.ready issued.place seed issued.allocation
  exact obtained_published_post a nodes active agent e dir patch row D label recv incoming L home payload
    eb supply privateWidth digits seed F origin route owned issued published banked physicalLayout directory marked counted
    startup fields headEq demand sf dest read index₀ slot reference copy advice residentFields copyHeader sameLayout
    resident gap network cell edgeID portID originalSite nativePorts preRegs usedPin profCost sources epoch issuedDir
    writer written source base packetOrigin cables cellCount rawBase who subtotal fresh areaSlots gateCount outputs width
    off ell (by rw [directory]; exact literal)

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalWriterPostRequest.lean
section

/-! # Fixed physical operands for each issued post-call proof -/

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


/-- Fixed operands of the native post-call proof at one original prefix. -/
structure WriterPostRequest where
  /-- Directory of the published private and live tasks. -/
  directory : Packing.Directory.Layout
  /-- Base address of the routing end offsets. -/
  offsets : ℕ
  /-- First word of the 37 routing controls. -/
  control : ℕ
  /-- Address of the live-pair directory. -/
  liveStart : ℕ
  /-- Number of live ports represented by the directory. -/
  portCount : ℕ
  /-- Exterior budget stored in the packet. -/
  limit : ℕ
  /-- Time reserved for the argument preparation and private calls. -/
  budget : ℕ
  /-- Physical boot arena on this prefix. -/
  startup : StartupArena
  /-- Bit capacity of the compiled profile. -/
  reserve : ℕ
  /-- Number of cube axis labels encoded in the positive header. -/
  axes : ℕ
  /-- Number of symbols in the outer alphabet. -/
  groups : ℕ
  /-- Bound on the declaration slots of the positive header. -/
  cap : ℕ
  /-- Number of physical reader input bits. -/
  query : ℕ
  /-- Number of available reader guesses. -/
  guesses : ℕ
  /-- Number of gates in the chosen reader. -/
  gates : ℕ
  /-- Number of bits encoding the original pin index. -/
  indexWidth : ℕ
  /-- Number of parameters of the paired table. -/
  parameters : ℕ
  /-- Number of scalar identifiers in the coefficient reader. -/
  scalars : ℕ
  /-- Selected batch size. -/
  batch : ℕ
  /-- Length at which the schedule is evaluated. -/
  length : ℕ
  /-- Logarithmic exponent of the local-work bound. -/
  logPower : ℕ
  /-- Charge of the chosen reader program. -/
  readerTicks : ℕ
  /-- Exponent of the public-work schedule. -/
  alpha : ℝ
  /-- Exterior exponent used in the local-work bound. -/
  exponent : ℝ
  /-- First sort depth of the installed geometry directory. -/
  wp : ℕ
  /-- Second sort depth of the installed geometry directory. -/
  wd : ℕ
  /-- Number of digits allocated for a local packet count. -/
  privateSize : ℕ
  /-- Positive fields decoded from this prefix. -/
  fields : PositiveFields reserve axes groups cap a.cube.teams a.dim w
  /-- The startup frame is the one given by the actual team public bank. -/
  head : frame=startup.frame
  /-- The installed widths and windows fit the task and support both final charges. -/
  feasible : a.DeployedFeasiblePost startup directory control reserve axes groups cap w query guesses gates indexWidth
    batch wp wd privateSize limit ⌈publicWork (a.cube.n+1) alpha batch length (teams+1)⌉₊
    ⌈localWork (a.cube.n+1) logPower alpha exponent batch length (teams+1)⌉₊ readerTicks (teams+1) parameters scalars
  /-- Start of the routing output. -/
  destination : ℕ
  /-- The writer restores the protected banks on this actual prefix. -/
  readback : BootedPinStart.PublishedSourceReadback a nodes active agent startup fields destination
    (6+3*gates+query) indexWidth
  /-- Team slot in the startup arena. -/
  team : Fin startup.teams
  /-- Offset used to locate the advice in the team public bank. -/
  slot : ℕ
  /-- Reference packet actually installed at this team. -/
  packet : ReferencePacket w pinBits
  /-- Frame used to broadcast the reference data. -/
  copy : BroadcastFrame
  /-- Layout used to read this team’s advice. -/
  advice : AdviceLayout
  /-- The reference packet uses the pin layout of the chosen wiring. -/
  layout : (startup.operands team slot packet).layout = G.pinLayout agent (args agent).ibase (args agent).hbase (args agent).starbase
  /-- Spacing reserved between private demands. -/
  gap : ℕ
  /-- Executable budget words preceding the signed profile. -/
  base : Fin 81 → Word w
  /-- Origin stored in the signed packet. -/
  packetOrigin : ℕ
  /-- Number of physical cable positions in the extension. -/
  cables : ℕ
  /-- Number of physical cells in the extension. -/
  cells : ℕ
  /-- Address of the raw tally. -/
  rawBase : ℕ
  /-- This team’s physical ordinal. -/
  who : ℕ
  /-- Width of a subtotal word. -/
  subtotal : ℕ
  /-- Beginning of the native allocation area. -/
  fresh : ℕ
  /-- Number of available allocation slots. -/
  areaSlots : ℕ
  /-- Size of the installed geometry gate table. -/
  gateCount : ℕ
  /-- Number of output words in the located geometry table. -/
  outputs : ℕ
  /-- Physical word width recorded in the extension. -/
  width : ℕ
  /-- Offset used to stripe the literal data. -/
  off : ℕ
  /-- Width of an installed literal stripe. -/
  stripe : ℕ
  /-- The installed packet extension is the signed geometry and budget literal. -/
  literal : packet.extension=signedProfileExtension a base directory packetOrigin cables cells rawBase who subtotal
    fresh areaSlots gateCount outputs width off stripe

variable {a nodes active agent}
set_option quotPrecheck false
local notation3 (prettyPrint := false) "writer(" p ")" =>
  @obtained_writer_post (a:=a) (nodes:=nodes) (active:=active) (agent:=agent)
    (ext:=ext) (fields:=(p).fields) (headEq:=(p).head) (read:=(p).readback) (demand:=0)
    (sf:=(p).feasible) (index₀:=(p).team) (slot:=(p).slot) (reference:=(p).packet) (copy:=(p).copy)
    (advice:=(p).advice) (copyHeader:=(p).fields.bits) (sameLayout:=(p).layout) (literal:=(p).literal)
    (dir:=(p).directory) (offsets:=(p).offsets) (ctl:=(p).control) (live:=(p).liveStart)
    (ports:=(p).portCount) (X:=(p).limit) (budget:=(p).budget) (startup:=(p).startup)
    (reserve:=(p).reserve) (axes:=(p).axes) (groups:=(p).groups) (cap:=(p).cap) (query:=(p).query)
    (guesses:=(p).guesses) (gates:=(p).gates) (indexWidth:=(p).indexWidth) (parameters:=(p).parameters) (scalars:=(p).scalars)
    (batch:=(p).batch) (length:=(p).length) (logPower:=(p).logPower) (readerTicks:=(p).readerTicks) (α:=(p).alpha) (ξ:=(p).exponent)
    (wp:=(p).wp) (wd:=(p).wd) (B:=(p).privateSize)
    (dest:=(p).destination) (gap:=(p).gap) (base:=(p).base) (packetOrigin:=(p).packetOrigin) (cables:=(p).cables)
    (cellCount:=(p).cells) (rawBase:=(p).rawBase) (who:=(p).who) (subtotal:=(p).subtotal) (fresh:=(p).fresh)
    (areaSlots:=(p).areaSlots) (gateCount:=(p).gateCount) (outputs:=(p).outputs) (width:=(p).width)
    (off:=(p).off) (ell:=(p).stripe)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
/-- The remaining evidence is the native writer, report and call data on this same prefix. -/
def WriterPostRequest.Port (q : WriterPostRequest a nodes active agent) : Prop := type_of% writer(q)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
/-- Eliminate the native residual evidence once on the abstract prefix. -/
theorem WriterPostRequest.run (q : WriterPostRequest a nodes active agent) : q.Port := writer(q)

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalWriterPostLayout.lean
section

/-! # Recover the native post-call charge across the installed layout equality -/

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

/-- The recorded argument, private-call and final clocks of the original team. -/
def WriterPostRequest.Charge : Prop :=
  PinStart.ChargedPost a.id (fun i => (nodes i).start) request.budget a request.startup
    (6+3*request.gates+request.query) request.indexWidth (request.parameters+request.scalars) w
    ⌈publicWork (a.cube.n+1) request.alpha request.batch request.length (teams+1)⌉₊
    ⌈localWork (a.cube.n+1) request.logPower request.alpha request.exponent request.batch request.length (teams+1)⌉₊
    (cubeCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
      (argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s))
    (TeamRowClock.physicalCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s) active agent

variable {b : SignedTaskArena.Layout} (layoutEq : a=b)
    (other : PinStart.JointPrefix b.id (fun i => (nodes i).start)) (visits : HEq active other)
    (directory : Packing.Directory.Layout) (directoryEq : request.directory=directory)
    (offsets ctl live ports : ℕ) (controlEq : request.control=ctl)

set_option maxHeartbeats 1500000 in
/-- Use the same startup, physical packet and numeric budget at an equal native
layout. The local routing arrays are those used by the receiving writer. -/
def WriterPostRequest.atLayout : WriterPostRequest b nodes other agent :=
  { directory := directory
    offsets := offsets
    control := ctl
    liveStart := live
    portCount := ports
    limit := request.limit
    budget := request.budget
    startup := request.startup
    reserve := request.reserve
    axes := request.axes
    groups := request.groups
    cap := request.cap
    query := request.query
    guesses := request.guesses
    gates := request.gates
    indexWidth := request.indexWidth
    parameters := request.parameters
    scalars := request.scalars
    batch := request.batch
    length := request.length
    logPower := request.logPower
    readerTicks := request.readerTicks
    alpha := request.alpha
    exponent := request.exponent
    wp := request.wp
    wd := request.wd
    privateSize := request.privateSize
    fields := by subst b; exact request.fields
    head := request.head
    feasible := by subst b; rw [← directoryEq,← controlEq]; exact request.feasible
    destination := request.destination
    readback := by subst b; obtain rfl := eq_of_heq visits; exact request.readback
    team := request.team
    slot := request.slot
    packet := request.packet
    copy := request.copy
    advice := request.advice
    layout := request.layout
    gap := request.gap
    base := request.base
    packetOrigin := request.packetOrigin
    cables := request.cables
    cells := request.cells
    rawBase := request.rawBase
    who := request.who
    subtotal := request.subtotal
    fresh := request.fresh
    areaSlots := request.areaSlots
    gateCount := request.gateCount
    outputs := request.outputs
    width := request.width
    off := request.off
    stripe := request.stripe
    literal := by subst b; rw [← directoryEq]; exact request.literal }

/-- Changing the native layout's name preserves the bits of the recorded header. -/
theorem WriterPostRequest.atLayout_header :
    (request.atLayout layoutEq other visits directory directoryEq offsets ctl live ports controlEq).fields.bits=request.fields.bits := by
  subst b
  obtain rfl := eq_of_heq visits
  rfl

set_option maxHeartbeats 1500000 in
/-- Transport the completed native charge back to the original issued prefix. -/
theorem WriterPostRequest.chargedOfLayout
    (done : (request.atLayout layoutEq other visits directory directoryEq offsets ctl live ports controlEq).Charge) : request.Charge := by
  subst b
  obtain rfl := eq_of_heq visits
  exact done

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalWriterPostAtOwner.lean
section

/-! # Bind the selected physical owner in a native post-call proof -/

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

open RoutingISA.Transmission TeamContraction.ProcessorSlots TeamContraction.JointHeader
open PackedHistoryCircuit RoutingISA.CompactMachine Diagonal.Layout Routing DiagonalTallyPacketEmit TeamScales BorderVNP.Cube.Tally
set_option maxHeartbeats 3300000
set_option maxRecDepth 7500

variable {A : Type} [Fintype A] {D : LengthDeclaration a.cube.n a.cube.header.d}
    {label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d}
    {recv : A → Fin a.cube.cells} {incoming : A → ℕ}
variable {wire : WireLayout (teams+1) r₀ link} {common : List Bool}
  {publicAt : HeaderExterior wire common → Fin (teams+1) → Arg → Word w}
  {macroAt : HeaderExterior wire common → Fin (teams+1) → TeamOpcode.Macros w 8}
  {regsAt : HeaderExterior wire common → Fin (teams+1) → Bank w}
  {memAt : HeaderExterior wire common → Fin (teams+1) → Memory w}
  {F : PreparationFrame G wire a.cube D common col publicAt macroAt regsAt memAt}
  {origin : HeaderExterior wire common}
  {proto : DiagonalTallyPacketEmit.Frame} {amount : ℕ}
  {route : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) (greedyOwner teams a.cube.b a.cube.s label recv incoming)}

variable (owned : F.ReturnedOwnershipAt a origin ext proto amount route (PinStart.ownedVisits (ar:=a.cube) (fun i => (nodes i).start) active))
variable {a nodes active agent}

set_option quotPrecheck false
local notation3 (prettyPrint := false) "bound(" request "," receipt ")" =>
  (fun fit cells emission data patch row (E I P : Type) (points : Fintype P) entries layout home payload
      external supply privateWidth digits cursor seed =>
    (request).run fit cells emission data patch row E I P A points inferInstance D label recv incoming
      entries layout home payload external supply privateWidth digits cursor seed wire common publicAt macroAt regsAt memAt
      F origin proto amount route receipt)

set_option maxHeartbeats 1500000 in
/-- The report and call operands still to be read after the source replay and its
actual ownership history have already been bound. -/
def WriterPostRequest.AtOwner (request : WriterPostRequest a nodes active agent) : Prop := type_of% bound(request,owned)

set_option maxHeartbeats 1500000 in
/-- Fill in the source replay and its genuine ownership reading, preserving all
remaining dependent report and cell inputs. -/
theorem WriterPostRequest.runAtOwner (request : WriterPostRequest a nodes active agent)
  (owned : F.ReturnedOwnershipAt a origin ext proto amount route (PinStart.ownedVisits (ar:=a.cube) (fun i => (nodes i).start) active)) :
    request.AtOwner (F:=F) (origin:=origin) (label:=label) (recv:=recv) (incoming:=incoming) := bound(request,owned)

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalOriginalPostWriterFamily.lean
section

/-! # Physical post requests on the original positive starts -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.SignedTaskArena Routing JointHeader

/-- Build a post request at every actual positive exterior and native prefix
for the header observed on its physical wires. -/
def OriginalWriterFamily {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    {pin : Fin d → Bool} (task : SignedTaskArena.Layout)
    (boot : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
    (L : WireLayout (R+1) r link) (fixed : Block (R+1)) : Type :=
  (x : {ext // PositiveExterior G args pin w ext}) →
    (active : PinStart.JointPrefix task.id (fun i => (boot x i).start)) → (u : Fin (R+1)) →
    (p : PositiveFields task.cube.header.profile task.cube.n task.cube.header.d task.cube.header.cap task.cube.teams task.dim w) →
    p.bits=observed L x.val fixed → FragmentRows.WriterPostRequest task (boot x) active u

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalIssuedSourceGeometry.lean
section

/-! # The actual history geometry fields of the issued signed argument -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open VPVNP.BurstRAM RoutingISA CellPacket SignedTaskArena CellSparse Packet Source
open Packing.Inherited FrozenTape SiteWords LiveWords DiagonalTallyCellReports

variable {aSlots cap d t wp wd hdr ctrl : ℕ} {R B U V E Z : Type}
    {a : SignedTaskArena.Layout} (dir : Packing.Directory.Layout)
    (S : FrozenTape.Schema R B) (L : FrozenTape.Schema U V) (entry : Fin dir.entries ↪ Fin aSlots)
    (known : Fin aSlots → List (List Factor)) (sh : ∀ i, (S.tags i).length≤cap) (lh : ∀ i, (L.tags i).length≤cap)
    (priv : Fin (a.cube.cells+1) → E) (rep : Fin (a.cube.cells+1) → List (List E)) (arg : E → ℕ)
    (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin aSlots → Fin a.cube.cells)
    (off box : Fin aSlots → ℕ) (ptr : Fin dir.entries → Z) (base : ℕ → ℕ) (slot : Fin dir.entries → ℕ)
    (body : Fin dir.entries → List Factor) (rows : CellControlRows.Layout) (raw : ℕ → ℕ)
set_option quotPrecheck false
local_atom "G" => directory S L (originalBoxes entry known) sh lh priv rep arg x y cells off box
local_atom "template₀" => template S L (originalBoxes entry known) sh lh priv rep
local_atom "site" => cellOf S L x y cells
local_atom "fields" => fun i => scalarArgs (cap:=cap) S L x y off box ((roster aSlots S L).get i)
local_atom "pubRoom" => (a.cube.cells+1)+(G).words.length+(a.cube.cells+1)≤2^wp
local_atom "descRoom" => (a.cube.cells+1)+(Schema.coords ((G).referenceRows ptr).length).length+(a.cube.cells+1)≤2^wd

set_option maxHeartbeats 950000 in
/-- The frozen history's physically placed outputs supply all public template
and hidden ordinal fields of the pre-call. The spare cell participates in the
sort, while the finite gadget count and each private box pointer are read on
the genuine submitted real cell. -/
theorem issuedSourceGeometry (hf : pubRoom) (hs : descRoom) (physical : ℕ → Placed (Fin dir.entries))
    (moved : physical=Terminal.placeAt (signedPlaces (a:=a) (ctl:=ctrl) (H:=hdr) G ptr base slot body rows raw hf hs))
    (pp : ℕ → ℕ × ℕ) (sent : ∀ j, (pp j.val).1=(cells (entry j)).val)
    (chart : ReportLayout) (count : ∀ c : Fin a.cube.cells, ∃ b, (G).reports c.castSucc=countFields b chart.gadgets chart.countWidth)
    (fits : ∀ j, hdr+(boxBody (body j)).length≤dir.description) :
    Nonempty (dir.OriginalBoxRows pp (fun c : Fin a.cube.cells => physical c.val)) ∧
    TypedBatch.SourceFootprint (fun c : Fin (a.cube.cells+1) => physical c.val) ((template₀).directory site arg fields) ∧
    (a.cube.cells+1)+(template₀).atoms.length+(a.cube.cells+1)≤2^wp ∧
    (a.cube.cells+1)+(Schema.coords (template₀).chunkLabels.length).length+(a.cube.cells+1)≤2^wd ∧
    (∀ c : Fin a.cube.cells, (physical c.val).reports.length=chart.gadgets) ∧
    (∀ c : Fin a.cube.cells, ∀ v ∈ (physical c.val).reports, v.length=chart.countWidth) ∧
    (∀ c : ℕ, ∀ j, (physical c).headerWidth+(boxBody ((physical c).factors j)).length≤dir.description) := by
  let pl := signedPlaces (a:=a) (ctl:=ctrl) (H:=hdr) G ptr base slot body rows raw hf hs
  have atSlot (c : Fin (a.cube.cells+1)) : physical c.val=pl c := by
    rw [moved]
    exact congrArg pl (Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ c.isLt)))
  have shape : TypedBatch.SourceShape (fun c : Fin (a.cube.cells+1) => physical c.val) G := by
    rw [show (fun c : Fin (a.cube.cells+1) => physical c.val)=pl from funext atSlot]
    exact ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  let ungrouped := (template₀).directory site arg fields
  have same : (G).words.length=ungrouped.words.length :=
    ungrouped.regroup_wordCapacity (anchor S L x y) rfl (anchored S L x y cells)
  have volume : TypedBatch.SourceFootprint (fun c : Fin (a.cube.cells+1) => physical c.val) ungrouped :=
    ⟨shape.footprint.publicWords.trans same,fun c => congrArg List.length (shape.boxes c)⟩
  have pub : (G).words.length=(template₀).atoms.length := same.trans ((template₀).wordCapacity site arg fields)
  have chunks := directory_chunk_count S L (originalBoxes entry known) sh lh priv rep arg x y cells off box ptr
  have reports (c : Fin a.cube.cells) : (physical c.val).reports=(G).reports c.castSucc := shape.reports c.castSucc
  refine ⟨⟨originalPlacedRows dir pp S L entry known sh lh priv rep arg x y cells off box _
    (fun c => shape.boxes c.castSucc) sent⟩,volume,?_,?_,?_,?_,?_⟩
  · rwa [←pub]
  · rwa [chunks]
  · intro c
    obtain ⟨b,hb⟩ := count c
    rw [reports c,hb,countFields_length]
  · intro c v hv
    obtain ⟨b,hb⟩ := count c
    rw [reports c,hb] at hv
    change v ∈ List.ofFn _ at hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact List.length_ofFn
  · intro c j
    rw [moved]
    exact fits j

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end
