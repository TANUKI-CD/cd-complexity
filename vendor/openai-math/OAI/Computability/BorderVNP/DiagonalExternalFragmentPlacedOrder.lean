-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalIssuedChargeDomains
import OAI.Computability.BorderVNP.DiagonalFundedRosterOnVisits
import OAI.Computability.BorderVNP.DiagonalCalendarFundedReportIntervals
import OAI.Computability.BorderVNP.DiagonalDispatchReportPhysicalFrame
import OAI.Computability.BorderVNP.DiagonalSignedControlWordRoom
import OAI.Computability.BorderVNP.DiagonalPublishedFrontWindows
import OAI.Computability.BorderVNP.DiagonalReportEmissionOwners
import OAI.Computability.BorderVNP.DiagonalRoutedOriginalOwnerWords
import OAI.Computability.BorderVNP.DiagonalCalendarArgumentScalars
import OAI.Computability.BorderVNP.DiagonalSelectedReachedPacket
import OAI.Computability.BorderVNP.DiagonalSignedCountWordRoom
import OAI.Computability.BorderVNP.DiagonalSlottedReturnedReport
import OAI.Computability.BorderVNP.DiagonalCandidateOpenedMemory
import OAI.Computability.BorderVNP.DiagonalExternalFragmentLiveOrder
import OAI.Computability.BorderVNP.CellSparseExteriorUnique

set_option Elab.async true

-- OAI/Computability/BorderVNP/DiagonalSupportedFundedRoster.lean
section

/-! # The funded native roster on a restored supported prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)

local_atom "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local_atom "U" => fun x u => (B x u).start
local_atom "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local_atom "active" => PinStart.preCallSupport U id
local_atom "ib" => fun u => (args u).ibase
local_atom "hb" => fun u => (args u).hbase
local_atom "sb" => fun u => (args u).starbase
local_atom "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)


open RoutingISA.Evaluator.ScheduleClock DiagonalTallyCellReports _root_.OAI.Computability.BorderVNP.Cube.Physical.NativeLedger

variable (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ PinStart.preCallSupport
      (fun x u => (B x u).start) id ext}) (u : Fin (R+1)), let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id SparseExterior.driver n (pub u) (TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n))
        node.start.bank node.memory node.pins node.used limit)
    {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
    (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
      (Σ c : Physical.Broadcast axes groups cap,
        ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
          (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl)
          id i ⟨code q,c,claim⟩) ≃ Σ v : Route q,Report i q v)
    (f : PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report) (u : Fin (R+1))

local_atom "T" => supportedTeam id B limit burst room next
local_atom "activePrefix" => (decoder.supported limit burst room next Route Report routed).val.symm f
local_atom "bare" => routedBareTuple routed f

open RoutingISA.FragmentRows CellSparse CellSparse.Packet CellPacket.Supplement SignedTaskArena

local_atom "starts" => fun j => (B (bare).1 j).start
local_atom "nativeCut" => (B (bare).1 u).start.argumentRosterCut ((bare).2 u)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 6500 in
/-- The original funded fragment and its chosen patch also issue the call
on the supported inverse of this very source, report tape and subtotal. -/
theorem PreparedHistoryDecoder.supported_fundedRoster
    {sa : SignedTaskArena.Layout} {fr : FragmentRows.Layout} {orig : Memory w}
    {fit₀ : fr.Fits w (readings orig)} {cells : sa.fragments.cells=fr.cells}
    (e : SparseEmission sa fr orig fit₀ cells) {team frame offsets ctl live ports : ℕ}
    {data : ℕ → ℕ → Bool} {Site : Type}
    (patch : SparsePatch Site (sa.controlRows team frame offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((sa.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) sa.cube.cells)) →
      SparseCell sa fr orig data i.val) {description : ℕ}
    (launch : SparseEmission.NativeInputAt id starts ((bare).2 u) e patch row description)
    (atMemory : e.output=(nativeCut).2.1) :
    let st := T (activePrefix).1 u
    let pr := (activePrefix).2 u
    let vis := prefixVisits st pr
    let parts := (argumentVisitsEquiv st.pub (install SparseExterior.driver n st.routines)
      vis.reports.val.2.1 vis.reports.val.2.2).symm vis.arguments
    ∃ src : SparseCallInput st.pub parts.2.1.val.2.2,
      ProducedRoster sa (sa.controlRows team frame offsets ctl live ports) (readings parts.1.val.2.2)
        patch.placed patch.geometry patch.extra src := by
  apply PreparedHistoryDecoder.supported_producedRoster SparseExterior.driver id G pub reg pin L headerWidth code args
    fixed hw size base fit B decoder limit burst room next routed f u sa (sa.controlRows team frame offsets ctl live ports)
    patch.placed patch.geometry patch.extra
  exact ⟨launch.native.source,launch.rosterOnVisits id starts ((bare).2 u) e patch row atMemory⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 6500 in
/-- The same physical patch supplies the positive team's control rows,
including its own frame read from public operand zero on that prefix. -/
theorem PreparedHistoryDecoder.supported_fundedPatch
    {sa : SignedTaskArena.Layout} {fr : FragmentRows.Layout} {orig : Memory w}
    {fit₀ : fr.Fits w (readings orig)} {cells : sa.fragments.cells=fr.cells}
    (e : SparseEmission sa fr orig fit₀ cells) {team offsets ctl live ports : ℕ}
    {data : ℕ → ℕ → Bool} {Site : Type}
    (patch : SparsePatch Site (sa.controlRows team ((nativeCut).1 0).val offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((sa.controlRows team ((nativeCut).1 0).val offsets ctl live ports).toLayout.before (readings e.output) sa.cube.cells)) →
      SparseCell sa fr orig data i.val) {description : ℕ}
    (launch : SparseEmission.NativeInputAt id starts ((bare).2 u) e patch row description)
    (atMemory : e.output=(nativeCut).2.1) :
    let st := T (activePrefix).1 u
    let pr := (activePrefix).2 u
    let vis := prefixVisits st pr
    let parts := (argumentVisitsEquiv st.pub (install SparseExterior.driver n st.routines)
      vis.reports.val.2.1 vis.reports.val.2.2).symm vis.arguments
    ∃ (Orig : Type) (placed : ℕ → CellPacket.Placed Orig) (geometry : ℕ → ℕ) (extras : ℕ → List CellSparse.Record)
      (src : SparseCallInput st.pub parts.2.1.val.2.2),
      ProducedRoster sa (sa.controlRows team (st.pub 0).val offsets ctl live ports) (readings parts.1.val.2.2)
        placed geometry extras src := by
  intro st pr vis parts
  have same := PreparedHistoryDecoder.supported_sparseCut SparseExterior.driver id G pub reg pin L headerWidth
    code args fixed hw size base fit B decoder limit burst room next routed f u
  have frame : (st.pub 0).val=((nativeCut).1 0).val := congrArg (fun a => (a.1 0).val) same
  obtain ⟨src,issued⟩ := PreparedHistoryDecoder.supported_fundedRoster id G pub reg pin L headerWidth code
    args fixed hw size base fit B decoder limit burst room next routed f u e patch row launch atMemory
  refine ⟨Site,patch.placed,patch.geometry,patch.extra,src,?_⟩
  exact (congrArg (fun base => ProducedRoster sa (sa.controlRows team base offsets ctl live ports)
    (readings parts.1.val.2.2) patch.placed patch.geometry patch.extra src) frame).mpr issued

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

local_atom "transfer" =>
  @PreparedHistoryDecoder.supported_fundedPatch R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols
    Edge Hist id G pub reg pin L headerWidth code args fixed hw size base fit B decoder limit burst room next Route Report routed

/-- The decoded program fixes its own public and private operands when
applying the funded patch observation to the original proposal. -/
theorem PreparedHistoryDecoder.fundedRouteObserver : type_of% (transfer) := transfer

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalMatchingSourceThroughReports.lean
section

/-! # The actual signed source words before the argument writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing PackedHistoryCircuit
open BorderVNP.Cube Cube.Physical Cube.Scatter Cube.TeamRows Scatter.Assignment DiagonalTallyPacketEmit
open FiniteEvaluator Evaluator SignedPrep Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit
open Packing.Directory CellAddressPhysical Cube.MeanChoice Cube.LabelIndex Cube.NativeIntervals Cube.HostScatter
open TeamContraction.JointHeader CubeHeaderInstall LocalRow Physical.NativeAssignments
open Diagonal.ExternalSew Diagonal.ExternalSew.Fragments Cube.HostAddress DiagonalTallyCellReports DiagonalTallyAllocation
open CellMacro.Generator CompactMachine
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500

variable {R r t pins₀ link inner n w V wordSize entries desc D sz np d k b : ℕ}
    {Edge : Type} {G : Wiring R r t pins₀ link inner n Edge}
    {pin : Fin pins₀ → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {H : Fin (R+1) → TeamHistory w} {ib hb sb : Fin (R+1) → ℕ}
    {owner : ℕ → Fin (R+1)} (task : SignedTaskArena.Layout)
    {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    {σ : Type} [Fintype σ]
local_atom "dir" => freeDirectory R r (G.program.length+t) link V wordSize entries desc
local_atom "pinRows" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
variable    (N : Network D (FreeBlock R V) (fun _ => wordSize)) (cell : N.Site → Fin task.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin sz) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : FreeBlock R V ↪ Fin np)
    (F : Fields sz task.cube.cables np task.cube.cells d k b σ) (x : Fin (R+1) → σ → Bool)
    (original : Fin entries ↪ N.Site)
    (bounds : (freeDirectory R r (G.program.length+t) link V wordSize entries desc).DestinationBounds)
    (base geo gap : ℕ) (profile mid : Fin (R+1) → Memory w)
    {decl : LengthDeclaration task.cube.n task.cube.header.d} {group : Fin task.cube.header.d → Fin (R+1)}
    {template : Frame} {id : TableEntry task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s → ℕ} {count : ℕ}
    (alphabet : 0<task.cube.header.d)
    (owned : TeamRows.Returns (Fin (R+1)) task.cube w)
    (scan : ∀ u, ReportsThrough (owned.pub u) (owned.macros u) (owned.finalRegs u) (owned.output u))
local_atom "live" => (Function.Embedding.refl (FreeBlock R V))
local_atom "privateRows" => NativeDemands.privatePair N cell edgeID portID dir original live gap
local_atom "liveRows" => NativeDemands.livePair N cell edgeID portID dir original live gap
variable {f : ReturnedDelivery G pin ext L (freeDirectory R r (G.program.length+t) link V wordSize entries desc)
  (NativeDemands.privatePair N cell edgeID portID (freeDirectory R r (G.program.length+t) link V wordSize entries desc)
    original (Function.Embedding.refl (FreeBlock R V)) gap)
  (NativeDemands.livePair N cell edgeID portID (freeDirectory R r (G.program.length+t) link V wordSize entries desc)
    original (Function.Embedding.refl (FreeBlock R V)) gap)
  owner task.cube.cellBank task.cube.cellStride H (fun u => G.pinLayout u (ib u) (hb u) (sb u))}
local notation3 (prettyPrint := false) "head(" u ")" => ((H u).pub 0).val
local notation3 (prettyPrint := false) "pr(" u ")" => privateLayout (head(u)) geo task.cube.cables task.cube.cells (dir).entries (dir).description gap
local_atom "tabs" => bases geo task.cube.cables task.cube.cells (dir).entries
local notation3 (prettyPrint := false) "p₀(" u ")" => ISA.placement (readings (mid u)) (pr(u)).raw
local notation3 (prettyPrint := false) "l₀(" u ")" => ISA.placement (readings (mid u)) (tabs).livePairs
local notation3 (prettyPrint := false) "published(" u ")" => ISA.publish (mid u) (head(u)) base ((dir).directory (p₀(u)) (l₀(u)))
local notation3 (prettyPrint := false) "canonical(" u ")" => ISA.publish (mid u) (head(u)) base ((dir).directory privateRows liveRows)
local_atom "dataRows" => NativeDemands.rows N cell edgeID portID dir original live gap
local_atom "recv" => NativeDemands.receiver N cell edgeID portID dir original live gap bounds
local_atom "amount" => fun i : Fin (dataRows).length => dataRows[i.val].width
local_atom "labels" => meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d alphabet
local_atom "ownerMap" => greedyOwner (blocks:=task.cube.header.blocks) (K:=task.cube.K) (h:=task.cube.h) R task.cube.b task.cube.s labels recv amount

local_atom "edgeOrder" => NativeDemands.cableOrder N cell edgeID

private theorem mean_host_capacity {depth cables C : ℕ} {Port Data : Type} [Fintype Data] {bit : Port → ℕ}
    (a : CubeArena.Layout) (model : Network depth Port bit) (tile : model.Site → Fin C)
    (ord : model.CrossingEdge tile ≃ Fin cables) (toCell : Data → Fin C) (size : Data → ℕ)
    (positive : 0<a.header.d) {volume : ℝ} {mass : ℕ}
    (budget : PackedLabelBudget model tile toCell size volume mass (a.header.d^(a.n+1)))
    (lane : 0<a.h*a.b) (blocks : a.header.blocks=blocksFor volume (a.h*a.b) (a.header.d^(a.n+1))) :
    let label := meanPackedLabel model tile toCell size (List.finRange C) a.n a.header.d positive
    ∀ u,load (cablePair ord (crossSrc model tile) (crossDst model tile) label)
      (crossWidth model tile ∘ ord.symm) u ≤ a.header.blocks*(a.h*a.b) := by
  intro label u
  rw [blocks]
  exact load_le_blocks ord (crossSrc model tile) (crossDst model tile) (crossWidth model tile) label
    (fun e => e.2) ((Nat.cast_nonneg _).trans budget.dataVolume) lane (pow_pos positive _)
    (meanPackedLoads model tile toCell size (List.finRange C) (List.nodup_finRange _)
      (by ext; simp) a.n a.header.d positive budget).1 u

include G owned task N cell aux siteID edgeID portID F x original bounds base geo gap profile mid alphabet in
/-- The native writer recovers both endpoint and literal source words in the physical
host-scatter image at the original compact owner of each cell. -/
theorem SharedWriters.matching_source_at_hosts
    (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) task.cube.header.blocks task.cube.K task.cube.h decl group)
    (handoff : OwnedHandoff f g src task.cube decl group template id count owned)
    (matchQ : Matching task.cube ownerMap decl (f.receivedRows g group))
    (observed : ObservedOwned task.cube decl group owned ownerMap (f.receivedRows g group) matchQ.val)
    (net : ∀ u, Represents N cell aux siteID edgeID portID F (x u)) (ids : ∀ c,(F.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k≤b) (wordFit : b≤w) (positive : 0<task.cube.cells)
    (img : ∀ u, Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) (x u) geo (readings (profile u)))
    (place : ∀ u,(pr(u)).Image (readings (profile u)) (dir).entries (readings (mid u)))
    (fit : ∀ u,(pr(u)).Fits w (readings (profile u)))
    (hdr : ∀ u,Header (head(u)) geo task.cube.cables task.cube.cells (dir).entries (readings (profile u)))
    (reserve : base+7*(dir).candidates≤geo) (endGeo : geo+5*task.cube.cables≤task.cube.header.header)
    (geoFit : geo<2^w) (teams : (dir).teams≤2^w) (procs : (dir).processors≤2^w) (fields : (dir).fields≤2^w)
    (literal : (dir).literal<2^w) (cells : task.cube.cells≤2^w) (stride : task.cube.cellStride≤2^w)
    (capacity : ∀ c,suppliedSize N cell c+gap+(∑ j,if cell (original j)=c then (dir).description else 0)≤task.cube.cellStride)
    {I : Type} [Fintype I] {sc : I → Fin task.cube.cells} {sid : I ↪ ℕ} {sw : I → ℕ}
    (B : Fin (R+1) → BroadcastFrame) (processor : ∀ u,Pins.ProcessorFields ((pinRows) u))
    {guess : Fin (R+1) → ℕ → Bool} (source : ∀ u,ProfileRouteInputs (processor u) (B u) (H u).pub (guess u) (canonical(u)))
    (team : ∀ u,(B u).team=u.val)
    (write : ∀ u,SlottedWriter task.cube dir privateRows liveRows ((pinRows) u) (H u).pub (mid u) base sc sid sw)
    {old : Fin (R+1) → Fin 81 → Word w} {fresh gates outputs width off ell controls X : ℕ}
    {Gbits : Fin (R+1) → List Bool} {claims : Fin (R+1) → List (List Bool)} {pad : Fin (R+1) → ℕ}
    {raw : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    (room : ∀ u,PinnedRawInput (ar:=task.cube) (D:=dir) (pp:=privateRows) (lp:=liveRows) (pub:=(H u).pub)
      (slotted:=mid u) (base:=base) (B u) (old u) fresh gates outputs width off ell controls
      (Gbits u) (claims u) (pad u) raw R X)
    (decoded : (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) raw.1),
      fun row j => readCode (task.cube.header.cap+1) (raw.2 row j))=decl)
    (history : ∀ u, ∃ (regs lastReg : Bank w) (events : List (TeamRAM.Event w)) (last : Memory w)
      (W : WriterHistory task.cube.n (Cube.Tally.selectorWidth task.cube.n task.cube.K task.cube.h)
        (H u).pub (H u).macros regs (canonical(u)) events lastReg last),
      DemandInput task.cube dir privateRows liveRows owner (H u).pub W.dataInput ∧
      src u=readings W.sharedInput)
    {volume : ℝ} {mass : ℕ}
    (budget : PackedLabelBudget N cell recv amount volume mass (task.cube.header.d^(task.cube.n+1)))
    (lane : 0<task.cube.h*task.cube.b)
    (blocks : task.cube.header.blocks=blocksFor volume (task.cube.h*task.cube.b) (task.cube.header.d^(task.cube.n+1)))
    (hg : 0<wordSize) (roomFree : r*(2*(G.program.length+t)+R*link)≤V*wordSize)
    (input : Fin pins₀ → Bool) (subst : ∀ u,Pins.SubstitutionAt ((pinRows) u) (Pins.extendGuess input) (H u).initial)
    {reports : Fin (R+1) → ReportLayout} (roster : ReceivedRows reports task.cube.cells)
    (sections : Fin (R+1) → OpenSuffix.Inputs)
    {beforeTasks : Fin (R+1) → BeforeTasks}
    (served : (∀ u (i : Fin (roster.cells u).length),
      readings (owned.output u) (task.cube.hostDirectory+2*(roster.order ⟨u,i⟩).val)=u.val) ∨
      ∀ u (i : Fin (roster.cells u).length), ownerMap matchQ.val.1
        (labels (roster.order ⟨u,i⟩) (chosen task.cube.b task.cube.s matchQ.val.1))=u)
    (opened : ∀ u, OpenSuffix.Placement (sections u) task.cube (beforeTasks u) (owned.pub u 0).val
      (readings (owned.output u))) :
    let slot := packedSlotEmbedding N cell edgeOrder labels task.cube.header.blocks (task.cube.h*task.cube.b)
      (mean_host_capacity task.cube N cell edgeOrder recv amount alphabet budget lane blocks)
    SourceWords N cell edgeID portID hg roomFree liveRows task.cube.cellBank task.cube.cellStride (freeBits G input)
      (routedEnds N cell ownerMap slot matchQ.val)
      (fun c => OpenSuffix.hostImage (owned.pub (roster.order.symm c).1 0).val
        (readings (owned.output (roster.order.symm c).1))) := by
  intro slot
  choose regs lastReg events last W demand shared using history
  have keys (u : Fin (R+1)) (j : (dir).DestinationKey) :
      (dir).keyPlacement privateRows liveRows j=(dir).keyPlacement (p₀(u)) (l₀(u)) j :=
    NativeDemands.returned_key_placements N cell edgeID portID dir original live gap (fun _ => rfl)
      aux siteID F (x u) (net u) ids fieldRoom (head(u)) geo (readings (profile u)) (readings (mid u))
      (img u) (place u) (fit u) j
  have rowsEq (u : Fin (R+1)) : (dir).directory privateRows liveRows=(dir).directory (p₀(u)) (l₀(u)) :=
    (dir).directory_congr_keys _ _ _ _ bounds (keys u)
  have images (u : Fin (R+1)) : canonical(u)=published(u) := congrArg (ISA.publish (mid u) (head(u)) base) (rowsEq u)
  have tables := writer.matching_host_tables task dir N cell aux siteID edgeID portID F x original live bounds
    base geo gap profile mid alphabet symbols handoff matchQ observed net ids fieldRoom hk wordFit positive
    (fun _ => rfl) img place fit hdr reserve endGeo geoFit teams procs fields literal cells stride capacity
    B processor (fun u => images u ▸ source u) team (fun u => (write u).withKeyPlacements (keys u))
    (fun u => (room u).commonPlacement (rowsEq u)) decoded (fun u => by
      rw [←images u]
      exact ⟨regs u,lastReg u,events u,last u,W u,(demand u).ready,(demand u).records,shared u⟩)
  obtain ⟨pointers,intervalMem,earlier,row,tab⟩ := tables
  have stored : LivePlacement N cell edgeID portID (l₀(0)) := live_placement_of_image N cell edgeID portID aux siteID F
    (net 0) ids fieldRoom original (head(0)) geo (dir).description gap (readings (profile 0)) (readings (mid 0))
    (img 0) (place 0)
  have placement : LivePlacement N cell edgeID portID liveRows := fun a => (keys 0 (.inr a)).trans (stored a)
  have pointer (u : Fin (R+1)) : (hostLayout (owned).pub (owned).output u).cells=task.cube.hostDirectory :=
    (opened u).pointer
  have freeOwner (z : FreePort R r (G.program.length+t)) :
      let c := cell (N.attach (freeLane hg roomFree z).1)
      owner c.val=group (labels c (chosen task.cube.b task.cube.s matchQ.val.1)) := by
    intro c
    have rawOwner := free_owner_on_writer N cell edgeID portID hg roomFree privateRows liveRows (demand 0) placement z
    have same := writer.data_owner_after_owned symbols handoff observed 0 (W 0) (demand 0).ready (demand 0).records
      (shared 0) (pointer 0) c
    exact Fin.ext (rawOwner.symm.trans (same.trans (tab.cellOwner 0 c)))
  have rosterOwner (u : Fin (R+1)) (i : Fin (roster.cells u).length) :
      group (labels (roster.order ⟨u,i⟩) (chosen task.cube.b task.cube.s matchQ.val.1))=u := by
    rcases served with raw | logical
    · have word := tab.cellOwner u (roster.order ⟨u,i⟩)
      rw [pointer u] at word
      exact Fin.ext (word.symm.trans (raw u i))
    · exact (congrFun observed.allocation (labels (roster.order ⟨u,i⟩) (chosen task.cube.b task.cube.s matchQ.val.1))).symm.trans (logical u i)
  have before := native_source_words_at_inputs writer symbols handoff observed N cell edgeID portID edgeOrder labels tab
    (mean_host_capacity task.cube N cell edgeOrder recv amount alphabet budget lane blocks) hg roomFree placement input subst
    freeOwner pointers rfl rfl le_rfl
  have index (c : Fin task.cube.cells) :
      group (labels c (chosen task.cube.b task.cube.s matchQ.val.1))=(roster.order.symm c).1 := by
    obtain ⟨⟨u,i⟩,rfl⟩ := roster.order.surjective c
    exact (rosterOwner u i).trans (congrArg Sigma.fst (roster.order.symm_apply_apply ⟨u,i⟩)).symm
  have memories : hostWords labels (chosen task.cube.b task.cube.s matchQ.val.1) group owned.pub owned.output =
      (fun c => OpenSuffix.hostImage (owned.pub (roster.order.symm c).1 0).val
        (readings (owned.output (roster.order.symm c).1))) := by
    funext c
    change OpenSuffix.hostImage _ (readings (owned.output (group _)))=_
    rw [index c]
  rw [memories] at before
  exact before

include G owned scan task N cell aux siteID edgeID portID F x original bounds base geo gap profile mid alphabet in
/-- The actual owned output and its control and report successors suffice to read both
routed endpoints and the original free inputs, before any sparse argument is fitted. -/
theorem SharedWriters.matching_source_through_reports
    (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) task.cube.header.blocks task.cube.K task.cube.h decl group)
    (handoff : OwnedHandoff f g src task.cube decl group template id count owned)
    (matchQ : Matching task.cube ownerMap decl (f.receivedRows g group))
    (observed : ObservedOwned task.cube decl group owned ownerMap (f.receivedRows g group) matchQ.val)
    (net : ∀ u, Represents N cell aux siteID edgeID portID F (x u)) (ids : ∀ c,(F.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k≤b) (wordFit : b≤w) (positive : 0<task.cube.cells)
    (img : ∀ u, Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) (x u) geo (readings (profile u)))
    (place : ∀ u,(pr(u)).Image (readings (profile u)) (dir).entries (readings (mid u)))
    (fit : ∀ u,(pr(u)).Fits w (readings (profile u)))
    (hdr : ∀ u,Header (head(u)) geo task.cube.cables task.cube.cells (dir).entries (readings (profile u)))
    (reserve : base+7*(dir).candidates≤geo) (endGeo : geo+5*task.cube.cables≤task.cube.header.header)
    (geoFit : geo<2^w) (teams : (dir).teams≤2^w) (procs : (dir).processors≤2^w) (fields : (dir).fields≤2^w)
    (literal : (dir).literal<2^w) (cells : task.cube.cells≤2^w) (stride : task.cube.cellStride≤2^w)
    (capacity : ∀ c,suppliedSize N cell c+gap+(∑ j,if cell (original j)=c then (dir).description else 0)≤task.cube.cellStride)
    {I : Type} [Fintype I] {sc : I → Fin task.cube.cells} {sid : I ↪ ℕ} {sw : I → ℕ}
    (B : Fin (R+1) → BroadcastFrame) (processor : ∀ u,Pins.ProcessorFields ((pinRows) u))
    {guess : Fin (R+1) → ℕ → Bool} (source : ∀ u,ProfileRouteInputs (processor u) (B u) (H u).pub (guess u) (canonical(u)))
    (team : ∀ u,(B u).team=u.val)
    (write : ∀ u,SlottedWriter task.cube dir privateRows liveRows ((pinRows) u) (H u).pub (mid u) base sc sid sw)
    {old : Fin (R+1) → Fin 81 → Word w} {fresh gates outputs width off ell controls X : ℕ}
    {Gbits : Fin (R+1) → List Bool} {claims : Fin (R+1) → List (List Bool)} {pad : Fin (R+1) → ℕ}
    {raw : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    (room : ∀ u,PinnedRawInput (ar:=task.cube) (D:=dir) (pp:=privateRows) (lp:=liveRows) (pub:=(H u).pub)
      (slotted:=mid u) (base:=base) (B u) (old u) fresh gates outputs width off ell controls
      (Gbits u) (claims u) (pad u) raw R X)
    (decoded : (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) raw.1),
      fun row j => readCode (task.cube.header.cap+1) (raw.2 row j))=decl)
    (history : ∀ u, ∃ (regs lastReg : Bank w) (events : List (TeamRAM.Event w)) (last : Memory w)
      (W : WriterHistory task.cube.n (Cube.Tally.selectorWidth task.cube.n task.cube.K task.cube.h)
        (H u).pub (H u).macros regs (canonical(u)) events lastReg last),
      DemandInput task.cube dir privateRows liveRows owner (H u).pub W.dataInput ∧
      src u=readings W.sharedInput)
    {volume : ℝ} {mass : ℕ}
    (budget : PackedLabelBudget N cell recv amount volume mass (task.cube.header.d^(task.cube.n+1)))
    (lane : 0<task.cube.h*task.cube.b)
    (blocks : task.cube.header.blocks=blocksFor volume (task.cube.h*task.cube.b) (task.cube.header.d^(task.cube.n+1)))
    (hg : 0<wordSize) (roomFree : r*(2*(G.program.length+t)+R*link)≤V*wordSize)
    (input : Fin pins₀ → Bool) (subst : ∀ u,Pins.SubstitutionAt ((pinRows) u) (Pins.extendGuess input) (H u).initial)
    {reports : Fin (R+1) → ReportLayout} (roster : ReceivedRows reports task.cube.cells)
    (sections : Fin (R+1) → OpenSuffix.Inputs)
    {post : Fin (R+1) → AfterTasks} {beforeTasks : Fin (R+1) → BeforeTasks}
    {banks : Fin (R+1) → CellBanks.Layout} {cursor : Fin (R+1) → ReportCursor} {description : Fin (R+1) → ℕ}
    (served : (∀ u (i : Fin (roster.cells u).length),
      readings (owned.output u) (task.cube.hostDirectory+2*(roster.order ⟨u,i⟩).val)=u.val) ∨
      ∀ u (i : Fin (roster.cells u).length), ownerMap matchQ.val.1
        (labels (roster.order ⟨u,i⟩) (chosen task.cube.b task.cube.s matchQ.val.1))=u)
    (ready : ∀ u, OpenSuffix.Ready (sections u) (owned.pub u 0).val (readings (owned.output u)) w)
    (opened : ∀ u, OpenSuffix.Placement (sections u) task.cube (beforeTasks u) (owned.pub u 0).val
      (readings (owned.output u)))
    (alloc : ∀ u,ReportAllocation (beforeTasks u) (post u) (banks u) (reports u) (roster.cells u) (cursor u))
    (seed : ∀ u,PreparedReportInput (owned.pub u) (scan u).controls.val.2.2 (roster.cells u) (cursor u) (description u))
    (origins : ∀ u,(banks u).bankStart=task.cube.cellBank) (strides : ∀ u,(banks u).stride=task.cube.cellStride)
    (widths : ∀ u (i : Fin (roster.cells u).length),((roster.cells u).get i).supplied=suppliedSize N cell (roster.order ⟨u,i⟩)) :
    let slot := packedSlotEmbedding N cell edgeOrder labels task.cube.header.blocks (task.cube.h*task.cube.b)
      (mean_host_capacity task.cube N cell edgeOrder recv amount alphabet budget lane blocks)
    SourceWords N cell edgeID portID hg roomFree liveRows task.cube.cellBank task.cube.cellStride (freeBits G input)
      (routedEnds N cell ownerMap slot matchQ.val)
      (fun c => readings (scan (roster.order.symm c).1).reports.val.2.2) := by
  intro slot
  have before := writer.matching_source_at_hosts task N cell aux siteID edgeID portID F x original bounds base geo gap
    profile mid alphabet owned symbols handoff matchQ observed net ids fieldRoom hk wordFit positive img place fit
    hdr reserve endGeo geoFit teams procs fields literal cells stride capacity B processor source team write room decoded
    history budget lane blocks hg roomFree input subst roster sections served opened
  have placement : LivePlacement N cell edgeID portID liveRows :=
    Diagonal.ExternalSew.live_pair_slots N cell edgeID portID original gap
  exact roster.sourceWords_through_reports N cell edgeID portID hg roomFree liveRows task.cube.cellBank task.cube.cellStride
    (freeBits G input) (routedEnds N cell ownerMap slot matchQ.val) scan task.cube sections placement ready opened alloc seed
    origins strides widths before

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReportSourceChart.lean
section

/-! # The actual signed source words before the argument writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing PackedHistoryCircuit
open BorderVNP.Cube Cube.Physical Cube.Scatter Cube.TeamRows Scatter.Assignment DiagonalTallyPacketEmit
open FiniteEvaluator Evaluator SignedPrep Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit
open Packing.Directory CellAddressPhysical Cube.MeanChoice Cube.LabelIndex Cube.NativeIntervals Cube.HostScatter
open TeamContraction.JointHeader CubeHeaderInstall LocalRow Physical.NativeAssignments
open Diagonal.ExternalSew Diagonal.ExternalSew.Fragments Cube.HostAddress DiagonalTallyCellReports DiagonalTallyAllocation
open CellMacro.Generator CompactMachine
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500

variable {R r t pins₀ link inner n w V wordSize entries desc D sz ne np d k b : ℕ}
    {Edge : Type} {G : Wiring R r t pins₀ link inner n Edge}
    {pin : Fin pins₀ → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {H : Fin (R+1) → TeamHistory w} {ib hb sb : Fin (R+1) → ℕ}
    {owner : ℕ → Fin (R+1)} (task : SignedTaskArena.Layout)
    {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    {σ : Type} [Fintype σ]
local_atom "dir" => freeDirectory R r (G.program.length+t) link V wordSize entries desc
local_atom "pinRows" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
variable    (N : Network D (FreeBlock R V) (fun _ => wordSize)) (cell : N.Site → Fin task.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin sz) (edgeID : N.Edge ↪ Fin ne) (portID : FreeBlock R V ↪ Fin np)
    (F : Fields sz ne np task.cube.cells d k b σ) (x : Fin (R+1) → σ → Bool)
    (original : Fin entries ↪ N.Site)
    (bounds : (freeDirectory R r (G.program.length+t) link V wordSize entries desc).DestinationBounds)
    (base geo gap : ℕ) (profile mid : Fin (R+1) → Memory w)
    {decl : LengthDeclaration task.cube.n task.cube.header.d} {group : Fin task.cube.header.d → Fin (R+1)}
    {template : Frame} {id : TableEntry task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s → ℕ} {count : ℕ}
    (alphabet : 0<task.cube.header.d)
    (owned : TeamRows.Returns (Fin (R+1)) task.cube w)
    (scan : ∀ u, ReportsThrough (owned.pub u) (owned.macros u) (owned.finalRegs u) (owned.output u))
local_atom "live" => (Function.Embedding.refl (FreeBlock R V))
local_atom "privateRows" => NativeDemands.privatePair N cell edgeID portID dir original live gap
local_atom "liveRows" => NativeDemands.livePair N cell edgeID portID dir original live gap
variable {f : ReturnedDelivery G pin ext L (freeDirectory R r (G.program.length+t) link V wordSize entries desc)
  (NativeDemands.privatePair N cell edgeID portID (freeDirectory R r (G.program.length+t) link V wordSize entries desc)
    original (Function.Embedding.refl (FreeBlock R V)) gap)
  (NativeDemands.livePair N cell edgeID portID (freeDirectory R r (G.program.length+t) link V wordSize entries desc)
    original (Function.Embedding.refl (FreeBlock R V)) gap)
  owner task.cube.cellBank task.cube.cellStride H (fun u => G.pinLayout u (ib u) (hb u) (sb u))}
local notation3 (prettyPrint := false) "head(" u ")" => ((H u).pub 0).val
local notation3 (prettyPrint := false) "pr(" u ")" => privateLayout (head(u)) geo task.cube.cables task.cube.cells (dir).entries (dir).description gap
local_atom "tabs" => bases geo task.cube.cables task.cube.cells (dir).entries
local notation3 (prettyPrint := false) "p₀(" u ")" => ISA.placement (readings (mid u)) (pr(u)).raw
local notation3 (prettyPrint := false) "l₀(" u ")" => ISA.placement (readings (mid u)) (tabs).livePairs
local notation3 (prettyPrint := false) "published(" u ")" => ISA.publish (mid u) (head(u)) base ((dir).directory (p₀(u)) (l₀(u)))
local notation3 (prettyPrint := false) "canonical(" u ")" => ISA.publish (mid u) (head(u)) base ((dir).directory privateRows liveRows)
local_atom "dataRows" => NativeDemands.rows N cell edgeID portID dir original live gap
local_atom "recv" => NativeDemands.receiver N cell edgeID portID dir original live gap bounds
local_atom "amount" => fun i : Fin (dataRows).length => dataRows[i.val].width
local_atom "labels" => meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d alphabet
local_atom "ownerMap" => greedyOwner (blocks:=task.cube.header.blocks) (K:=task.cube.K) (h:=task.cube.h) R task.cube.b task.cube.s labels recv amount

local_atom "edgeOrder" => NativeDemands.cableOrder N cell edgeID



include G owned task N cell aux siteID edgeID portID F x original bounds base geo gap profile mid alphabet in
/-- The original chart's chosen owner and slot recover physical host words
without requiring a local report from any team. -/
theorem SharedWriters.matching_host_in_chart
    (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) task.cube.header.blocks task.cube.K task.cube.h decl group)
    (handoff : OwnedHandoff f g src task.cube decl group template id count owned)
    (issuedOwner : (BorderVNP.Cube.Packet task.cube.n task.cube.header.d task.cube.header.blocks →
      BorderVNP.Cube.Selector task.cube.n task.cube.K task.cube.h) → Fin task.cube.header.d → Fin (R+1))
    (matchQ : Matching task.cube issuedOwner decl (f.receivedRows g group))
    (observed : ObservedOwned task.cube decl group owned issuedOwner (f.receivedRows g group) matchQ.val)
    (net : ∀ u, Represents N cell aux siteID edgeID portID F (x u)) (ids : ∀ c,(F.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k≤b) (wordFit : b≤w) (positive : 0<task.cube.cells)
    (img : ∀ u, Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) (x u) geo (readings (profile u)))
    (place : ∀ u,(pr(u)).Image (readings (profile u)) (dir).entries (readings (mid u)))
    (fit : ∀ u,(pr(u)).Fits w (readings (profile u)))
    (hdr : ∀ u,Header (head(u)) geo task.cube.cables task.cube.cells (dir).entries (readings (profile u)))
    (reserve : base+7*(dir).candidates≤geo) (endGeo : geo+5*task.cube.cables≤task.cube.header.header)
    (geoFit : geo<2^w) (teams : (dir).teams≤2^w) (procs : (dir).processors≤2^w) (fields : (dir).fields≤2^w)
    (literal : (dir).literal<2^w) (cells : task.cube.cells≤2^w) (stride : task.cube.cellStride≤2^w)
    (capacity : ∀ c,suppliedSize N cell c+gap+(∑ j,if cell (original j)=c then (dir).description else 0)≤task.cube.cellStride)
    {I : Type} [Fintype I] {sc : I → Fin task.cube.cells} {sid : I ↪ ℕ} {sw : I → ℕ}
    (B : Fin (R+1) → BroadcastFrame) (processor : ∀ u,Pins.ProcessorFields ((pinRows) u))
    {guess : Fin (R+1) → ℕ → Bool} (source : ∀ u,ProfileRouteInputs (processor u) (B u) (H u).pub (guess u) (canonical(u)))
    (team : ∀ u,(B u).team=u.val)
    (write : ∀ u,SlottedWriter task.cube dir privateRows liveRows ((pinRows) u) (H u).pub (mid u) base sc sid sw)
    {old : Fin (R+1) → Fin 81 → Word w} {fresh gates outputs width off ell controls X : ℕ}
    {Gbits : Fin (R+1) → List Bool} {claims : Fin (R+1) → List (List Bool)} {pad : Fin (R+1) → ℕ}
    {raw : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    (room : ∀ u,PinnedRawInput (ar:=task.cube) (D:=dir) (pp:=privateRows) (lp:=liveRows) (pub:=(H u).pub)
      (slotted:=mid u) (base:=base) (B u) (old u) fresh gates outputs width off ell controls
      (Gbits u) (claims u) (pad u) raw R X)
    (decoded : (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) raw.1),
      fun row j => readCode (task.cube.header.cap+1) (raw.2 row j))=decl)
    (history : ∀ u, ∃ (regs lastReg : Bank w) (events : List (TeamRAM.Event w)) (last : Memory w)
      (W : WriterHistory task.cube.n (Cube.Tally.selectorWidth task.cube.n task.cube.K task.cube.h)
        (H u).pub (H u).macros regs (canonical(u)) events lastReg last),
      DemandInput task.cube dir privateRows liveRows owner (H u).pub W.dataInput ∧
      src u=readings W.sharedInput)
    {volume : ℝ} {mass : ℕ}
    (budget : PackedLabelBudget N cell recv amount volume mass (task.cube.header.d^(task.cube.n+1)))
    (lane : 0<task.cube.h*task.cube.b)
    (blocks : task.cube.header.blocks=blocksFor volume (task.cube.h*task.cube.b) (task.cube.header.d^(task.cube.n+1)))
    (hg : 0<wordSize) (roomFree : r*(2*(G.program.length+t)+R*link)≤V*wordSize)
    (input : Fin pins₀ → Bool) (subst : ∀ u,Pins.SubstitutionAt ((pinRows) u) (Pins.extendGuess input) (H u).initial)
    {reports : Fin (R+1) → ReportLayout} (roster : ReceivedRows reports task.cube.cells)
    (sections : Fin (R+1) → OpenSuffix.Inputs)
    {beforeTasks : Fin (R+1) → BeforeTasks}
    (served : (∀ u (i : Fin (roster.cells u).length),
      readings (owned.output u) (task.cube.hostDirectory+2*(roster.order ⟨u,i⟩).val)=u.val) ∨
      ∀ u (i : Fin (roster.cells u).length), issuedOwner matchQ.val.1
        (labels (roster.order ⟨u,i⟩) (chosen task.cube.b task.cube.s matchQ.val.1))=u)
    (opened : ∀ u, OpenSuffix.Placement (sections u) task.cube (beforeTasks u) (owned.pub u 0).val
      (readings (owned.output u)))
    (cableCount : ne=task.cube.cables)
    (issuedSlot : LiveBit N cell ↪ Slot task.cube.n task.cube.header.d task.cube.header.blocks (task.cube.h*task.cube.b))
    (ownerEq : issuedOwner=ownerMap)
    (slotEq : ∀ bound : ∀ j,load (cablePair edgeOrder (crossSrc N cell) (crossDst N cell) labels)
        (crossWidth N cell ∘ (edgeOrder).symm) j≤task.cube.header.blocks*(task.cube.h*task.cube.b),
      packedSlotEmbedding N cell edgeOrder labels task.cube.header.blocks (task.cube.h*task.cube.b) bound=issuedSlot) :
    SourceWords N cell edgeID portID hg roomFree liveRows task.cube.cellBank task.cube.cellStride (freeBits G input)
      (routedEnds N cell issuedOwner issuedSlot matchQ.val)
      (fun c => OpenSuffix.hostImage (owned.pub (roster.order.symm c).1 0).val
        (readings (owned.output (roster.order.symm c).1))) := by
  subst ne
  subst issuedOwner
  have result := writer.matching_source_at_hosts task N cell aux siteID edgeID portID F x original bounds base geo gap
    profile mid alphabet owned symbols handoff matchQ observed net ids fieldRoom hk wordFit positive img place fit
    hdr reserve endGeo geoFit teams procs fields literal cells stride capacity B processor source team write room decoded
    history budget lane blocks hg roomFree input subst roster sections served opened
  simpa only [slotEq] using result

include G owned scan task N cell aux siteID edgeID portID F x original bounds base geo gap profile mid alphabet in
/-- The actual owned output and its control and report successors suffice to read both
routed endpoints and the original free inputs, before any sparse argument is fitted. -/
theorem SharedWriters.matching_source_through_chart
    (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) task.cube.header.blocks task.cube.K task.cube.h decl group)
    (handoff : OwnedHandoff f g src task.cube decl group template id count owned)
    (issuedOwner : (BorderVNP.Cube.Packet task.cube.n task.cube.header.d task.cube.header.blocks →
      BorderVNP.Cube.Selector task.cube.n task.cube.K task.cube.h) → Fin task.cube.header.d → Fin (R+1))
    (matchQ : Matching task.cube issuedOwner decl (f.receivedRows g group))
    (observed : ObservedOwned task.cube decl group owned issuedOwner (f.receivedRows g group) matchQ.val)
    (net : ∀ u, Represents N cell aux siteID edgeID portID F (x u)) (ids : ∀ c,(F.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k≤b) (wordFit : b≤w) (positive : 0<task.cube.cells)
    (img : ∀ u, Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) (x u) geo (readings (profile u)))
    (place : ∀ u,(pr(u)).Image (readings (profile u)) (dir).entries (readings (mid u)))
    (fit : ∀ u,(pr(u)).Fits w (readings (profile u)))
    (hdr : ∀ u,Header (head(u)) geo task.cube.cables task.cube.cells (dir).entries (readings (profile u)))
    (reserve : base+7*(dir).candidates≤geo) (endGeo : geo+5*task.cube.cables≤task.cube.header.header)
    (geoFit : geo<2^w) (teams : (dir).teams≤2^w) (procs : (dir).processors≤2^w) (fields : (dir).fields≤2^w)
    (literal : (dir).literal<2^w) (cells : task.cube.cells≤2^w) (stride : task.cube.cellStride≤2^w)
    (capacity : ∀ c,suppliedSize N cell c+gap+(∑ j,if cell (original j)=c then (dir).description else 0)≤task.cube.cellStride)
    {I : Type} [Fintype I] {sc : I → Fin task.cube.cells} {sid : I ↪ ℕ} {sw : I → ℕ}
    (B : Fin (R+1) → BroadcastFrame) (processor : ∀ u,Pins.ProcessorFields ((pinRows) u))
    {guess : Fin (R+1) → ℕ → Bool} (source : ∀ u,ProfileRouteInputs (processor u) (B u) (H u).pub (guess u) (canonical(u)))
    (team : ∀ u,(B u).team=u.val)
    (write : ∀ u,SlottedWriter task.cube dir privateRows liveRows ((pinRows) u) (H u).pub (mid u) base sc sid sw)
    {old : Fin (R+1) → Fin 81 → Word w} {fresh gates outputs width off ell controls X : ℕ}
    {Gbits : Fin (R+1) → List Bool} {claims : Fin (R+1) → List (List Bool)} {pad : Fin (R+1) → ℕ}
    {raw : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    (room : ∀ u,PinnedRawInput (ar:=task.cube) (D:=dir) (pp:=privateRows) (lp:=liveRows) (pub:=(H u).pub)
      (slotted:=mid u) (base:=base) (B u) (old u) fresh gates outputs width off ell controls
      (Gbits u) (claims u) (pad u) raw R X)
    (decoded : (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) raw.1),
      fun row j => readCode (task.cube.header.cap+1) (raw.2 row j))=decl)
    (history : ∀ u, ∃ (regs lastReg : Bank w) (events : List (TeamRAM.Event w)) (last : Memory w)
      (W : WriterHistory task.cube.n (Cube.Tally.selectorWidth task.cube.n task.cube.K task.cube.h)
        (H u).pub (H u).macros regs (canonical(u)) events lastReg last),
      DemandInput task.cube dir privateRows liveRows owner (H u).pub W.dataInput ∧
      src u=readings W.sharedInput)
    {volume : ℝ} {mass : ℕ}
    (budget : PackedLabelBudget N cell recv amount volume mass (task.cube.header.d^(task.cube.n+1)))
    (lane : 0<task.cube.h*task.cube.b)
    (blocks : task.cube.header.blocks=blocksFor volume (task.cube.h*task.cube.b) (task.cube.header.d^(task.cube.n+1)))
    (hg : 0<wordSize) (roomFree : r*(2*(G.program.length+t)+R*link)≤V*wordSize)
    (input : Fin pins₀ → Bool) (subst : ∀ u,Pins.SubstitutionAt ((pinRows) u) (Pins.extendGuess input) (H u).initial)
    {reports : Fin (R+1) → ReportLayout} (roster : ReceivedRows reports task.cube.cells)
    (sections : Fin (R+1) → OpenSuffix.Inputs)
    {post : Fin (R+1) → AfterTasks} {beforeTasks : Fin (R+1) → BeforeTasks}
    {banks : Fin (R+1) → CellBanks.Layout} {cursor : Fin (R+1) → ReportCursor} {description : Fin (R+1) → ℕ}
    (served : (∀ u (i : Fin (roster.cells u).length),
      readings (owned.output u) (task.cube.hostDirectory+2*(roster.order ⟨u,i⟩).val)=u.val) ∨
      ∀ u (i : Fin (roster.cells u).length), issuedOwner matchQ.val.1
        (labels (roster.order ⟨u,i⟩) (chosen task.cube.b task.cube.s matchQ.val.1))=u)
    (ready : ∀ u, OpenSuffix.Ready (sections u) (owned.pub u 0).val (readings (owned.output u)) w)
    (opened : ∀ u, OpenSuffix.Placement (sections u) task.cube (beforeTasks u) (owned.pub u 0).val
      (readings (owned.output u)))
    (alloc : ∀ u,ReportAllocation (beforeTasks u) (post u) (banks u) (reports u) (roster.cells u) (cursor u))
    (seed : ∀ u,PreparedReportInput (owned.pub u) (scan u).controls.val.2.2 (roster.cells u) (cursor u) (description u))
    (origins : ∀ u,(banks u).bankStart=task.cube.cellBank) (strides : ∀ u,(banks u).stride=task.cube.cellStride)
    (widths : ∀ u (i : Fin (roster.cells u).length),((roster.cells u).get i).supplied=suppliedSize N cell (roster.order ⟨u,i⟩))
    (cableCount : ne=task.cube.cables)
    (issuedSlot : LiveBit N cell ↪ Slot task.cube.n task.cube.header.d task.cube.header.blocks (task.cube.h*task.cube.b))
    (ownerEq : issuedOwner=ownerMap)
    (slotEq : packedSlotEmbedding N cell edgeOrder labels task.cube.header.blocks (task.cube.h*task.cube.b)
      (mean_host_capacity task.cube N cell edgeOrder recv amount alphabet budget lane blocks)=issuedSlot) :
    SourceWords N cell edgeID portID hg roomFree liveRows task.cube.cellBank task.cube.cellStride (freeBits G input)
      (routedEnds N cell issuedOwner issuedSlot matchQ.val)
      (fun c => readings (scan (roster.order.symm c).1).reports.val.2.2) := by
  subst ne
  subst issuedOwner
  subst issuedSlot
  exact writer.matching_source_through_reports task N cell aux siteID edgeID portID F x original bounds base geo gap
    profile mid alphabet owned scan symbols handoff matchQ observed net ids fieldRoom hk wordFit positive img place fit
    hdr reserve endGeo geoFit teams procs fields literal cells stride capacity B processor source team write room decoded
    history budget lane blocks hg roomFree input subst roster sections served ready opened alloc seed origins strides widths

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedHostSource.lean
section

/-! # Source RAM on the selected wired history before fitting any argument -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP
open VPVNP.ParseGrammar EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K Gadget : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pins link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local_atom "axes" => Fintype.card (Cube D)
local_atom "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local_atom "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
local_atom "C" => plan.compiled
local_atom "mass" => initialMass (D:=D) (k+1) r d copies header
local_atom "budget" => boundaryBudget S mass
local_atom "word₀" => 60*logWidth r (k+1)
local_atom "seedBlock" => GridHosts.inputBlockWidth r (k+1) axes d
local_atom "seedCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local_atom "desc" => seedDescriptionWidth (k+1) r axes d (header*logWidth r (k+1)) (BottomGridBank.bodyBudget seedCap)

variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local_atom "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local_atom "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local_atom "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local_atom "M" => (C).machine
local_atom "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
local_atom "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local_atom "net" => EnrichedTape.network (pins := pins) p fit position free count M leaf rfl q

open BorderVNP.Cube (TableEntry)
open BorderVNP.Cube.Physical Packing.CellAddresses Packing.BottomReports
open BorderVNP.Packing.RoutingOutputs.NativeDemands
open RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open DiagonalTallyAllocation DiagonalTallyCellReports ReportDirectory

variable {F : Type} [Field F] (cube : FixedCube F) (α ξ : ℝ)
    (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)

variable (parameters : RoutingISA.SignedTaskArena.Parameters)
local_atom "gap" => parameters.privateGap
local_atom "deliveries" => freeDirectory R r ((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))
  link tiles seedBlock ((fan S)^T*tiles) desc
local_atom "cell" => fun v : (net).Site => number (reduceMove (depth S (d+1) T) ((lastState).route.origin v))
local_atom "edge" => FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp (lastState).rows.edge
local_atom "port" => (finProdFinEquiv.toEmbedding : FreeBlock R tiles ↪ Fin ((R+1)*tiles))
local_atom "original" => originalDescriptionRows M leaf q deliveries rfl order
local_atom "live" => (Equiv.refl (FreeBlock R tiles)).toEmbedding
local_atom "B" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap

variable (arenaBase profileBits : ℕ)
local_atom "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local_atom "task" => (SignedTaskArena.Layout.mk arena (cube.cubeID e) parameters)
variable (frame origin : Fin (R+1) → ℕ)
local_atom "charts" => fun u : Fin (R+1) =>
  reportLayout (task).before (task).after (frame u)
    (RoutingOutputs.controlsBase (origin u) (arena).cables cells (deliveries).entries ((R+1)*tiles))
    parameters.parameters parameters.siteWidth parameters.bodyCap (arena).stop

open VPVNP.BurstRAM RoutingISA.Transmission BorderVNP.Routing CellMacro.Generator
open FiniteEvaluator Cube.HostAddress Cube.Scatter Cube.NativeIntervals
open Packing.CellAddressCircuit Packing.CellAddressPhysical RoutingOutputs Packing.Directory
open Diagonal.ExternalSew.Fragments CompactMachine
open Cube.Tally Cube.Scatter.Assignment DiagonalTallyPacketEmit
open TeamContraction.JointHeader

local_atom "allRows" => calibrated G₀ lit order position W code sites edges ports table words good
local_atom "privateRows" => NativeDemands.privatePair net cell edge port deliveries original live gap
local_atom "liveRows" => NativeDemands.livePair net cell edge port deliveries original live gap
local_atom "rosterOf" =>
  plan.signedReceivedRows p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits frame origin

local_atom "sizes" => placedSize net (B).programs
local_atom "rowsBudget" => (allRows).choose_spec q number edge port gap

set_option maxHeartbeats 8500000 in
/-- The selected network and its original compact roster read the authentic endpoints
and literals after the native host has copied the signed packet and singleton banks. -/
theorem issuedHostSource
    {x : Exterior R r link → Bool} {route : WireLayout (R+1) r link} {in₀ : Fin pins → Bool}
    {hist : Fin (R+1) → TeamHistory rw} {ib hb sb : Fin (R+1) → ℕ} {owner : ℕ → Fin (R+1)}
    {g : BorderVNP.Cube.SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    {decl : LengthDeclaration cube.pred (BorderVNP.Cube.alphabet α (k+1))}
    {group : Fin (BorderVNP.Cube.alphabet α (k+1)) → Fin (R+1)}
    {template : DiagonalTallyPacketEmit.Frame} {id : TableEntry cube.pred cube.b cube.h cube.copies cube.width → ℕ}
    {recordCount : ℕ} (owned : BorderVNP.Cube.TeamRows.Returns (Fin (R+1)) arena rw)
    {delivery : ReturnedDelivery G₁ in₀ x route deliveries privateRows liveRows owner (arena).cellBank (arena).cellStride
      hist (fun u => (G₁).pinLayout u (ib u) (hb u) (sb u))}
    (writer : SharedWriters delivery g src)
    (symbols : SymbolFrame g (src anchor) (arena).header.blocks cube.copies cube.h decl group)
    (handoff : OwnedHandoff delivery g src arena decl group template id recordCount owned)
    (matched : Matching arena (B).owners decl (delivery.receivedRows g group))
    (observed : ObservedOwned arena decl group owned (B).owners (delivery.receivedRows g group) matched.val)
    {levels ownerWidth fieldWord : ℕ} {σ : Type} [Fintype σ]
    (fields : Fields (B).siteRows (B).edgeRows (B).portRows cells levels ownerWidth fieldWord σ)
    (choice : Fin (R+1) → σ → Bool)
    (geometry : ∀ u, Packing.CellAddressPhysical.Represents net cell sizes (B).siteID edge port fields (choice u))
    (codes : ∀ c,(fields.cells c).val=c.val)
    (wordsFit : ∀ c, guessedSize net cell c+siteSize net cell c sizes+suppliedSize net cell c<2^fieldWord)
    (hk : ownerWidth≤fieldWord) (wordFit : fieldWord≤rw)
    (sourceFrame liveBase : ℕ) (before placed : Fin (R+1) → Memory rw)
    (image : ∀ u, Image fields ((B).siteID ∘ original) (port ∘ finProdFinEquiv.symm)
      (choice u) liveBase (readings (before u)))
    (slotted : ∀ u,(privateLayout ((hist u).pub 0).val liveBase (arena).cables cells (deliveries).entries
      (deliveries).description gap).Image (readings (before u)) (deliveries).entries (readings (placed u)))
    (fits : ∀ u,(privateLayout ((hist u).pub 0).val liveBase (arena).cables cells (deliveries).entries
      (deliveries).description gap).Fits rw (readings (before u)))
    (headerReads : ∀ u,Header ((hist u).pub 0).val liveBase (arena).cables cells (deliveries).entries
      (readings (before u)))
    (reserve : sourceFrame+7*(deliveries).candidates≤liveBase) (endGeo : liveBase+5*(arena).cables≤(arena).header.header)
    (geoFit : liveBase<2^rw) (teamsFit : R+1≤2^rw) (processors : r≤2^rw) (fieldsFit : (deliveries).fields≤2^rw)
    (literalFit : (deliveries).literal<2^rw) (cellsFit : cells≤2^rw) (strideFit : (arena).cellStride≤2^rw)
    (capacity : ∀ c,suppliedSize net cell c+gap+(∑ j,if cell (original j)=c then (deliveries).description else 0)≤(arena).cellStride)
    {I : Type} [Fintype I] {sc : I → Fin cells} {sid : I ↪ ℕ} {sw : I → ℕ}
    (bf : Fin (R+1) → BroadcastFrame) (processor : ∀ u,Pins.ProcessorFields ((G₁).pinLayout u (ib u) (hb u) (sb u)))
    {guess : Fin (R+1) → ℕ → Bool}
    (source : ∀ u,ProfileRouteInputs (processor u) (bf u) (hist u).pub (guess u)
      (ISA.publish (placed u) ((hist u).pub 0).val sourceFrame ((deliveries).directory privateRows liveRows)))
    (team : ∀ u,(bf u).team=u.val)
    (write : ∀ u,SlottedWriter arena deliveries privateRows liveRows ((G₁).pinLayout u (ib u) (hb u) (sb u))
      (hist u).pub (placed u) sourceFrame sc sid sw)
    {initialHeader : Fin (R+1) → Fin 81 → Word rw} {fresh gates outputs bits off ell ctl X : ℕ}
    {dataBits : Fin (R+1) → List Bool} {claims : Fin (R+1) → List (List Bool)} {padding : Fin (R+1) → ℕ}
    {raw : Broadcast cube.pred (BorderVNP.Cube.alphabet α (k+1)) (arena).header.cap}
    (rawInput : ∀ u,PinnedRawInput (ar:=arena) (D:=deliveries) (pp:=privateRows) (lp:=liveRows)
      (pub:=(hist u).pub) (slotted:=placed u) (base:=sourceFrame) (bf u) (initialHeader u) fresh gates outputs
      bits off ell ctl (dataBits u) (claims u) (padding u) raw R X)
    (decoded : (Fin.ofNat (cube.pred+1) (readCode (cube.pred+1) raw.1),
      fun pair j => readCode ((arena).header.cap+1) (raw.2 pair j))=decl)
    {writerReg : Fin (R+1) → Bank rw}
    (issued : ∀ u, HeaderWriterReceipt arena deliveries privateRows liveRows owner decl group
      ((G₁).pinLayout u (ib u) (hb u) (sb u)) (bf u) (hist u).pub (hist u).macros (writerReg u)
      (ISA.publish (placed u) ((hist u).pub 0).val sourceFrame ((deliveries).directory privateRows liveRows)))
    (sharedRead : ∀ u,src u=readings (issued u).history.sharedInput)
    (input : Fin pins → Bool)
    (subst : ∀ u,Pins.SubstitutionAt ((G₁).pinLayout u (ib u) (hb u) (sb u)) (Pins.extendGuess input) (hist u).initial)
    (sections : Fin (R+1) → OpenSuffix.Inputs)
    {pre : Fin (R+1) → BeforeTasks}
    (opened : ∀ u, OpenSuffix.Placement (sections u) (task).cube (pre u) (owned.pub u 0).val (readings (owned.output u))) :
    let freeRoom := issuedReportFreeRoom (D:=D) (pins:=pins) (d:=d) p fit free
    SourceWords net (B).cell (B).edgeID (B).portID hp.block freeRoom liveRows (arena).cellBank (arena).cellStride
      (freeBits G₁ input) (routedEnds net (B).cell (B).owners (B).slot matched.val)
      (fun c => OpenSuffix.hostImage (owned.pub (((rosterOf) matched.val).order.symm c).1 0).val
        (readings (owned.output (((rosterOf) matched.val).order.symm c).1))) := by
  intro freeRoom
  have positive : 0<cells := (Nat.zero_le _).trans_lt (number (fun _ => Classical.arbitrary _)).isLt
  exact writer.matching_host_in_chart (R:=R) (r:=r) (G:=G₁) (H:=hist) (D:=D) (V:=tiles)
    (wordSize:=seedBlock) (entries:=(fan S)^T*tiles) («desc»:=desc) (w:=rw)
    (d:=levels) (k:=ownerWidth) (b:=fieldWord) (ne:=(B).edgeRows) (np:=(B).portRows)
    (volume:=((R+1)*exterior ξ r (k+1) : ℕ)) («mass»:=TeamScales.width (k+1) (1/4))
    task net cell sizes (B).siteID edge port fields choice original
    (allRows).choose sourceFrame liveBase gap before placed hd owned symbols handoff (B).owners matched observed geometry codes wordsFit hk
    wordFit positive image slotted fits headerReads reserve endGeo geoFit teamsFit processors fieldsFit literalFit cellsFit
    strideFit capacity bf processor source team write rawInput decoded
    (fun u => ⟨writerReg u,(issued u).endReg,(issued u).events,(issued u).out,(issued u).history,
      (issued u).done.emission.demand,sharedRead u⟩) rowsBudget cube.block_pos rfl hp.block freeRoom
    input subst ((rosterOf) matched.val) sections (.inr (plan.issuedReportRosterOwner p fit W position code sites edges ports table words good seeds free count pos num hp q
      cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin matched.val))
    opened
    (plan.issuedReportCableCount p fit W position code sites edges ports table words good seeds free count pos num hp q
      cube α ξ calibrated lit hd number parameters arenaBase profileBits)
    (B).slot (plan.issuedReportOwnerMap p fit W position code sites edges ports table words good seeds free count pos num hp q
      cube α ξ calibrated lit hd number parameters arenaBase profileBits)
    (plan.issuedReportSlot p fit W position code sites edges ports table words good seeds free count pos num hp q
      cube α ξ calibrated lit hd number parameters arenaBase profileBits)

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedOneReportSource.lean
section

/-! # A physical report for one team on the selected wired history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP
open VPVNP.ParseGrammar EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K Gadget : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pins link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local_atom "axes" => Fintype.card (Cube D)
local_atom "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local_atom "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
local_atom "C" => plan.compiled
local_atom "mass" => initialMass (D:=D) (k+1) r d copies header
local_atom "budget" => boundaryBudget S mass
local_atom "word₀" => 60*logWidth r (k+1)
local_atom "seedBlock" => GridHosts.inputBlockWidth r (k+1) axes d
local_atom "seedCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local_atom "desc" => seedDescriptionWidth (k+1) r axes d (header*logWidth r (k+1)) (BottomGridBank.bodyBudget seedCap)

variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local_atom "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local_atom "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local_atom "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local_atom "M" => (C).machine
local_atom "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
local_atom "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local_atom "net" => EnrichedTape.network (pins := pins) p fit position free count M leaf rfl q

open BorderVNP.Cube (TableEntry)
open BorderVNP.Cube.Physical Packing.CellAddresses Packing.BottomReports
open BorderVNP.Packing.RoutingOutputs.NativeDemands
open RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open DiagonalTallyAllocation DiagonalTallyCellReports ReportDirectory

variable {F : Type} [Field F] (cube : FixedCube F) (α ξ : ℝ)
    (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)

variable (parameters : RoutingISA.SignedTaskArena.Parameters)
local_atom "gap" => parameters.privateGap
local_atom "deliveries" => freeDirectory R r ((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))
  link tiles seedBlock ((fan S)^T*tiles) desc
local_atom "cell" => fun v : (net).Site => number (reduceMove (depth S (d+1) T) ((lastState).route.origin v))
local_atom "edge" => FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp (lastState).rows.edge
local_atom "port" => (finProdFinEquiv.toEmbedding : FreeBlock R tiles ↪ Fin ((R+1)*tiles))
local_atom "original" => originalDescriptionRows M leaf q deliveries rfl order
local_atom "live" => (Equiv.refl (FreeBlock R tiles)).toEmbedding
local_atom "B" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap

variable (arenaBase profileBits : ℕ)
local_atom "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local_atom "task" => (SignedTaskArena.Layout.mk arena (cube.cubeID e) parameters)
variable (frame origin : Fin (R+1) → ℕ)
local_atom "charts" => fun u : Fin (R+1) =>
  reportLayout (task).before (task).after (frame u)
    (RoutingOutputs.controlsBase (origin u) (arena).cables cells (deliveries).entries ((R+1)*tiles))
    parameters.parameters parameters.siteWidth parameters.bodyCap (arena).stop

open VPVNP.BurstRAM RoutingISA.Transmission BorderVNP.Routing CellMacro.Generator
open FiniteEvaluator Cube.HostAddress Cube.Scatter Cube.NativeIntervals
open Packing.CellAddressCircuit Packing.CellAddressPhysical RoutingOutputs Packing.Directory
open Diagonal.ExternalSew.Fragments CompactMachine
open Cube.Tally Cube.Scatter.Assignment DiagonalTallyPacketEmit
open TeamContraction.JointHeader

local_atom "privateRows" => NativeDemands.privatePair net cell edge port deliveries original live gap
local_atom "liveRows" => NativeDemands.livePair net cell edge port deliveries original live gap
local_atom "rosterOf" =>
  plan.signedReceivedRows p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits frame origin

local_atom "sizes" => placedSize net (B).programs

set_option maxHeartbeats 8500000 in
/-- The selected team reads its own physical report. All other teams supply their
actual host copies without making a local report choice or fitting an argument. -/
theorem issuedSourceOneReport
    {x : Exterior R r link → Bool} {route : WireLayout (R+1) r link} {in₀ : Fin pins → Bool}
    {hist : Fin (R+1) → TeamHistory rw} {ib hb sb : Fin (R+1) → ℕ} {owner : ℕ → Fin (R+1)}
    {g : BorderVNP.Cube.SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    {decl : LengthDeclaration cube.pred (BorderVNP.Cube.alphabet α (k+1))}
    {group : Fin (BorderVNP.Cube.alphabet α (k+1)) → Fin (R+1)}
    {template : DiagonalTallyPacketEmit.Frame} {id : TableEntry cube.pred cube.b cube.h cube.copies cube.width → ℕ}
    {recordCount : ℕ} (owned : BorderVNP.Cube.TeamRows.Returns (Fin (R+1)) arena rw)
    (uTeam : Fin (R+1))
    (cut : ReportsThrough (owned.pub uTeam) (owned.macros uTeam) (owned.finalRegs uTeam) (owned.output uTeam))
    {delivery : ReturnedDelivery G₁ in₀ x route deliveries privateRows liveRows owner (arena).cellBank (arena).cellStride
      hist (fun u => (G₁).pinLayout u (ib u) (hb u) (sb u))}
    (writer : SharedWriters delivery g src)
    (symbols : SymbolFrame g (src anchor) (arena).header.blocks cube.copies cube.h decl group)
    (handoff : OwnedHandoff delivery g src arena decl group template id recordCount owned)
    (matched : Matching arena (B).owners decl (delivery.receivedRows g group))
    (observed : ObservedOwned arena decl group owned (B).owners (delivery.receivedRows g group) matched.val)
    {levels ownerWidth fieldWord : ℕ} {σ : Type} [Fintype σ]
    (fields : Fields (B).siteRows (B).edgeRows (B).portRows cells levels ownerWidth fieldWord σ)
    (choice : Fin (R+1) → σ → Bool)
    (geometry : ∀ u, Packing.CellAddressPhysical.Represents net cell sizes (B).siteID edge port fields (choice u))
    (codes : ∀ c,(fields.cells c).val=c.val)
    (wordsFit : ∀ c, guessedSize net cell c+siteSize net cell c sizes+suppliedSize net cell c<2^fieldWord)
    (hk : ownerWidth≤fieldWord) (wordFit : fieldWord≤rw)
    (sourceFrame liveBase : ℕ) (before placed : Fin (R+1) → Memory rw)
    (image : ∀ u, Image fields ((B).siteID ∘ original) (port ∘ finProdFinEquiv.symm)
      (choice u) liveBase (readings (before u)))
    (slotted : ∀ u,(privateLayout ((hist u).pub 0).val liveBase (arena).cables cells (deliveries).entries
      (deliveries).description gap).Image (readings (before u)) (deliveries).entries (readings (placed u)))
    (fits : ∀ u,(privateLayout ((hist u).pub 0).val liveBase (arena).cables cells (deliveries).entries
      (deliveries).description gap).Fits rw (readings (before u)))
    (headerReads : ∀ u,Header ((hist u).pub 0).val liveBase (arena).cables cells (deliveries).entries
      (readings (before u)))
    (reserve : sourceFrame+7*(deliveries).candidates≤liveBase) (endGeo : liveBase+5*(arena).cables≤(arena).header.header)
    (geoFit : liveBase<2^rw) (teamsFit : R+1≤2^rw) (processors : r≤2^rw) (fieldsFit : (deliveries).fields≤2^rw)
    (literalFit : (deliveries).literal<2^rw) (cellsFit : cells≤2^rw) (strideFit : (arena).cellStride≤2^rw)
    (capacity : ∀ c,suppliedSize net cell c+gap+(∑ j,if cell (original j)=c then (deliveries).description else 0)≤(arena).cellStride)
    {I : Type} [Fintype I] {sc : I → Fin cells} {sid : I ↪ ℕ} {sw : I → ℕ}
    (bf : Fin (R+1) → BroadcastFrame) (processor : ∀ u,Pins.ProcessorFields ((G₁).pinLayout u (ib u) (hb u) (sb u)))
    {guess : Fin (R+1) → ℕ → Bool}
    (source : ∀ u,ProfileRouteInputs (processor u) (bf u) (hist u).pub (guess u)
      (ISA.publish (placed u) ((hist u).pub 0).val sourceFrame ((deliveries).directory privateRows liveRows)))
    (team : ∀ u,(bf u).team=u.val)
    (write : ∀ u,SlottedWriter arena deliveries privateRows liveRows ((G₁).pinLayout u (ib u) (hb u) (sb u))
      (hist u).pub (placed u) sourceFrame sc sid sw)
    {initialHeader : Fin (R+1) → Fin 81 → Word rw} {fresh gates outputs bits off ell ctl X : ℕ}
    {dataBits : Fin (R+1) → List Bool} {claims : Fin (R+1) → List (List Bool)} {padding : Fin (R+1) → ℕ}
    {raw : Broadcast cube.pred (BorderVNP.Cube.alphabet α (k+1)) (arena).header.cap}
    (rawInput : ∀ u,PinnedRawInput (ar:=arena) (D:=deliveries) (pp:=privateRows) (lp:=liveRows)
      (pub:=(hist u).pub) (slotted:=placed u) (base:=sourceFrame) (bf u) (initialHeader u) fresh gates outputs
      bits off ell ctl (dataBits u) (claims u) (padding u) raw R X)
    (decoded : (Fin.ofNat (cube.pred+1) (readCode (cube.pred+1) raw.1),
      fun pair j => readCode ((arena).header.cap+1) (raw.2 pair j))=decl)
    {writerReg : Fin (R+1) → Bank rw}
    (issued : ∀ u, HeaderWriterReceipt arena deliveries privateRows liveRows owner decl group
      ((G₁).pinLayout u (ib u) (hb u) (sb u)) (bf u) (hist u).pub (hist u).macros (writerReg u)
      (ISA.publish (placed u) ((hist u).pub 0).val sourceFrame ((deliveries).directory privateRows liveRows)))
    (sharedRead : ∀ u,src u=readings (issued u).history.sharedInput)
    (input : Fin pins → Bool)
    (subst : ∀ u,Pins.SubstitutionAt ((G₁).pinLayout u (ib u) (hb u) (sb u)) (Pins.extendGuess input) (hist u).initial)
    (sections : Fin (R+1) → OpenSuffix.Inputs)
    {post : AfterTasks} {pre : Fin (R+1) → BeforeTasks}
    {banks : CellBanks.Layout} {cursor : ReportCursor} {description : ℕ}
    (ready : ∀ u, OpenSuffix.Ready (sections u) (owned.pub u 0).val (readings (owned.output u)) rw)
    (opened : ∀ u, OpenSuffix.Placement (sections u) (task).cube (pre u) (owned.pub u 0).val (readings (owned.output u)))
    (alloc : ReportAllocation (pre uTeam) post banks (charts uTeam) (((rosterOf) matched.val).cells uTeam) cursor)
    (seed : PreparedReportInput (owned.pub uTeam) cut.controls.val.2.2 (((rosterOf) matched.val).cells uTeam)
      cursor description)
    (bankStart : banks.bankStart=(arena).cellBank) (stride : banks.stride=(arena).cellStride) :
    let freeRoom := issuedReportFreeRoom (D:=D) (pins:=pins) (d:=d) p fit free
    ∃ memories : Fin (R+1) → Memory rw, memories uTeam=cut.reports.val.2.2 ∧
      (∀ t, t≠uTeam → readings (memories t)=OpenSuffix.hostImage (owned.pub t 0).val (readings (owned.output t))) ∧
      SourceWords net (B).cell (B).edgeID (B).portID hp.block freeRoom liveRows (arena).cellBank (arena).cellStride
        (freeBits G₁ input) (routedEnds net (B).cell (B).owners (B).slot matched.val)
        (fun c => readings (memories (((rosterOf) matched.val).order.symm c).1)) := by
  intro freeRoom
  have imageSource := plan.issuedHostSource p fit W position code sites edges ports table words good seeds free count
    pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin owned writer
    symbols handoff matched observed fields choice geometry codes wordsFit hk wordFit sourceFrame liveBase before
    placed image slotted fits headerReads reserve endGeo geoFit teamsFit processors fieldsFit literalFit cellsFit
    strideFit capacity bf processor source team write rawInput decoded issued sharedRead input subst sections opened
  have widths := plan.signedReceivedRows_widths p fit W position code sites edges ports table words good seeds free count
    pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin matched.val
  exact ((rosterOf) matched.val).sourceWords_one_report net (B).cell (B).edgeID (B).portID hp.block freeRoom liveRows
    (arena).cellBank (arena).cellStride (freeBits G₁ input) (routedEnds net (B).cell (B).owners (B).slot matched.val)
    arena sections uTeam cut (live_pair_slots net (B).cell (B).edgeID (B).portID original gap) ready
    (opened uTeam) alloc seed bankStart stride (fun i => (widths uTeam i).1.trans ((Packing.FinalReports.bank_sizes
      net (B).cell (fun v => ((B).programs v).program) (((rosterOf) matched.val).order ⟨uTeam,i⟩)).2.2)) imageSource

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarIssuedHostInstaller.lean
section

/-! # Selected host and single-report readings on the frozen calendar history -/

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

local_atom "n₁" => l+1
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
local_atom "tiles" => GridHosts.tileCount axes (d₁)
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
local_atom "J₁" => (fan S)^T₁*tiles
local_atom "description" => seedDescriptionWidth (l+1) (r₁) axes (d₁) (header*logWidth (r₁) (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁) (Fintype.card (Direction axes))))
local_atom "cap₁" => SeedPlan.profileReserve (r₁) (l+1)
local_atom "ceiling₁" => geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) (r₁) (l+1)
local_atom "dir₁" => freeDirectory (R₁) (r₁)
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description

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
local_atom "table₁" => (located₁).raw.reserve ceiling₁
local_atom "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local_atom "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local_atom "fresh₁" => (initial₁).next+7*(directory₁).candidates
local_atom "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local_atom "P₁" => (signedProgram (cube.cubeID paid)).program
local_atom "free₁" => (selectedSites).enrichedFree prog₁ P₁ (l+1) ec₁ ℓ₁
local_atom "geoSeed" => ((plan₁).execute tape₁ order₁ position Unit).choose
local_atom "arenaBase" =>
  Allocation.stop ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁ w₁
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit

local_atom "bounds₁" => cal.frozenSpliceBounds grid
local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local_atom "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local_atom "numberIDs" => (Fintype.equivFin identifiers).toEmbedding.trans Fin.valEmbedding
local_atom "qdim" => pairedTableParameters (l+1) size₁+Fintype.card identifiers
local notation3 (prettyPrint := false) "fullPin" h => (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode h

set_option cleanup.letToHave false
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

/-- Specialize host readback to the calendar’s original wired history and installed operand addresses. -/
noncomputable abbrev SignedCalendarAt.frozenIssuedHostSource
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F) (hist : history(values)) :=
  @SeedPlan.issuedHostSource D «m» _ F identifiers _ paid S R₁ r₁ pins₁ ℓ₁ l d₁ extra₁ 64 w₁ ec₁ (w₁+1)
    size₁ copies₁ T₁ header Q plan₁ prog₁ (geo₁).fits order₁ W₁ position tag₁ _ _ _ sites₁ edges₁ ports₁
    values ((geoSeed).eval x₁) (leaf(values)).property
    (fun t i z => ((ExternalSew.RowTrace.seedNumber S (d₁+1) t i) z).val) free₁ grid.count
    (Sum.inl : paid.Entry → identifiers) numberIDs (bounds₁).2.1 hist K _ cube scales.α ξ₁
    (bounds₁).1 (geo₁).literalSize (bounds₁).2.2 _ number₁ (selectedTask).p arenaBase cap₁
    (fun u => ((selectedSites).publicWords u 0).val) (fun _ => origin₁)

/-- Specialize the single-team return to the same calendar, leaving the other teams at their native host copies. -/
noncomputable abbrev SignedCalendarAt.frozenIssuedSourceOneReport
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F) (hist : history(values)) :=
  @SeedPlan.issuedSourceOneReport D «m» _ F identifiers _ paid S R₁ r₁ pins₁ ℓ₁ l d₁ extra₁ 64 w₁ ec₁ (w₁+1)
    size₁ copies₁ T₁ header Q plan₁ prog₁ (geo₁).fits order₁ W₁ position tag₁ _ _ _ sites₁ edges₁ ports₁
    values ((geoSeed).eval x₁) (leaf(values)).property
    (fun t i z => ((ExternalSew.RowTrace.seedNumber S (d₁+1) t i) z).val) free₁ grid.count
    (Sum.inl : paid.Entry → identifiers) numberIDs (bounds₁).2.1 hist K _ cube scales.α ξ₁
    (bounds₁).1 (geo₁).literalSize (bounds₁).2.2 _ number₁ (selectedTask).p arenaBase cap₁
    (fun u => ((selectedSites).publicWords u 0).val) (fun _ => origin₁)

/-- Use an established joint host reading at any one original team report on this calendar. -/
noncomputable abbrev SignedCalendarAt.frozenLiftHostReport
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F) (hist : history(values)) :=
  @SeedPlan.liftHostSourceOneReport D «m» _ F identifiers _ paid S R₁ r₁ pins₁ ℓ₁ l d₁ extra₁ 64 w₁ ec₁ (w₁+1)
    size₁ copies₁ T₁ header Q plan₁ prog₁ (geo₁).fits order₁ W₁ position tag₁ _ _ _ sites₁ edges₁ ports₁
    values ((geoSeed).eval x₁) (leaf(values)).property
    (fun t i z => ((ExternalSew.RowTrace.seedNumber S (d₁+1) t i) z).val) free₁ grid.count
    (Sum.inl : paid.Entry → identifiers) numberIDs (bounds₁).2.1 hist K _ cube scales.α ξ₁
    (bounds₁).1 (geo₁).literalSize (bounds₁).2.2 _ number₁ (selectedTask).p arenaBase cap₁
    (fun u => ((selectedSites).publicWords u 0).val) (fun _ => origin₁)

/-- Read a cell on the original selected owner named by the candidate report. -/
noncomputable abbrev SignedCalendarAt.frozenHostTeam
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F) (hist : history(values)) :=
  @SeedPlan.reportHostTeam D «m» _ F identifiers _ paid S R₁ r₁ pins₁ ℓ₁ l d₁ extra₁ 64 w₁ ec₁ (w₁+1)
    size₁ copies₁ T₁ header Q plan₁ prog₁ (geo₁).fits order₁ W₁ position tag₁ _ _ _ sites₁ edges₁ ports₁
    values ((geoSeed).eval x₁) (leaf(values)).property
    (fun t i z => ((ExternalSew.RowTrace.seedNumber S (d₁+1) t i) z).val) free₁ grid.count
    (Sum.inl : paid.Entry → identifiers) numberIDs (bounds₁).2.1 hist K _ cube scales.α ξ₁
    (bounds₁).1 (geo₁).literalSize (bounds₁).2.2 _ number₁ (selectedTask).p arenaBase cap₁
    (fun u => ((selectedSites).publicWords u 0).val) (fun _ => origin₁)

/-- The sparse cable array in the exported report has the deployed arena’s cable count. -/
noncomputable abbrev SignedCalendarAt.frozenHostCableCount
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F) (hist : history(values)) :=
  @SeedPlan.issuedReportCableCount D «m» _ F identifiers _ paid S R₁ r₁ pins₁ ℓ₁ l d₁ extra₁ 64 w₁ ec₁ (w₁+1)
    size₁ copies₁ T₁ header Q plan₁ prog₁ (geo₁).fits order₁ W₁ position tag₁ _ _ _ sites₁ edges₁ ports₁
    values ((geoSeed).eval x₁) (leaf(values)).property
    (fun t i z => ((ExternalSew.RowTrace.seedNumber S (d₁+1) t i) z).val) free₁ grid.count
    (Sum.inl : paid.Entry → identifiers) numberIDs (bounds₁).2.1 hist K _ cube scales.α ξ₁
    (bounds₁).1 (geo₁).literalSize (bounds₁).2.2 _ number₁ (selectedTask).p arenaBase cap₁

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCandidateLiteralHostSource.lean
section

/-! # Canonical host rows at the literal directory of an issued site -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank LocalRow BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

open CellMacro.Generator RoutingISA.CompactMachine PackedHistoryCircuit

variable {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits)
    (cell : N.Site → Fin task.cube.cells) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (origin gap : ℕ)
    (f : BroadcastFrame) (hdr : List Bool) (fields : Pins.ProcessorFields (a.operands u slot packet).layout)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (v : Fin g → Bool)
    (postPin : Bank w) (pinMem : Memory w)

variable {R X baseFrame literal : ℕ} {pp lp : ℕ → ℕ × ℕ} {word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration task.cube.n task.cube.header.d}
    {group : Fin task.cube.header.d → Fin (R+1)} {guesses : ℕ → Bool}
    {I A : Type} [Fintype I] {host : I → Fin task.cube.cells} {ids : I ↪ ℕ} {size : I → ℕ}
    {recv : A → Fin task.cube.cells} {amount : A → ℕ}
    (site : SignedPrep.CandidateSite (X:=X) task.cube { dir with literal := literal } pp lp word owner decl group baseFrame a.next
      (a.operands u slot packet).layout fields f guesses pub mac postPin pinMem host ids size N cell recv amount)

local_atom "pr" => privateLayout a.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
local_atom "tabs" => bases origin task.cube.cables task.cube.cells dir.entries

variable {task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields pub mac v postPin pinMem}

local_atom "canonP" => NativeDemands.privatePair N cell edgeID portID dir original live gap
local_atom "canonL" => NativeDemands.livePair N cell edgeID portID dir original live gap

/-- A site issued with an equal literal extent has the same observable rows,
published RAM and W writer on its original middle memory. The word-bound and
semantic row names refer to the canonical directory. -/
theorem PublishedPin.candidateCanonicalEntryAtLiteral
    (same : literal=dir.literal)
    (pin : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields
      pub mac v postPin pinMem site.geometryRegs site.geometry site.used site.profileCost)
    {ns cb lb wb : ℕ} {σ : Type} [Fintype σ] (aux : N.Site → ℕ) (ids : N.Site ↪ Fin ns)
    (geom : Fields ns task.cube.cables p task.cube.cells cb lb wb σ) (x : σ → Bool)
    (rep : Packing.CellAddressPhysical.Represents N cell aux ids edgeID portID geom x) (cells : ∀ c,(geom.cells c).val=c.val)
    (width : ∀ j,bits (live j)=dir.block)
    (small : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^wb)
    (image : Image geom (ids ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings site.geometry))
    (bounds : dir.DestinationBounds) :
    let raw := Directory.ISA.placement (readings site.middle) (pr).raw
    let resident := Directory.ISA.placement (readings site.middle) (tabs).livePairs
    (∀ j,dir.keyPlacement raw resident j=dir.keyPlacement canonP canonL j) ∧
      site.published.val.2.2=Directory.ISA.publish site.middle a.frame a.next (dir.directory canonP canonL) ∧
      Nonempty (SlottedWriter task.cube dir canonP canonL (a.operands u slot packet).layout pub site.middle a.next
        (Sum.elim (Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells))
          (cell ∘ original)) (numbered (reserveID (C:=task.cube.cells) (suppliedID N cell edgeID portID)))
        (Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)) (fun _ => dir.description))) ∧
      ∀ (head : ℕ) (written result : ℕ → ℕ) (signed : Bool),
        SignedTaskArena.ReportWords task head (readings (Directory.ISA.publish site.middle head a.next
          (dir.directory raw resident))) written result signed →
          SignedTaskArena.ReportWords task head (readings (Directory.ISA.publish site.middle head a.next
            (dir.directory canonP canonL))) written result signed := by
  subst literal
  exact PublishedPin.candidateCanonicalEntry (task:=task) (original:=original) (live:=live) (portID:=portID)
    site pin aux ids geom x rep cells width small image bounds

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalFragmentPlacedOrder.lean
section

/-! # Live-fragment order after placement at the actual final cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses Packing.Directory
open scoped Classical
open private end_le_start from OAI.Computability.BorderVNP.DiagonalPostInputMap
open private quotient from OAI.Computability.BorderVNP.PackedDirectoryBudget

variable {D C m R r w link V g entries desc : ℕ}
    (N : Network D (FreeBlock R V) (fun _ => g)) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m)
    (lp : ℕ → ℕ × ℕ) (placement : LivePlacement N cell edgeID finProdFinEquiv.toEmbedding lp)

local_atom "dir" => freeDirectory R r w link V g entries desc
local_atom "ord" => finProdFinEquiv.toEmbedding

/-- The dense base of an actual free word when viewed inside its receiving cell. -/
noncomputable def portStart (c : Fin C) (a : FreeBlock R V) (atCell : cell (N.attach a) = c) :=
  CellSlabs.start (suppliedRow N cell c edgeID ord) (suppliedWidth N cell c) (.inr ⟨a,atCell⟩)

include placement in
theorem placed_at (c : Fin C) (a : FreeBlock R V) (atCell : cell (N.attach a) = c) :
    lp (a.1.val*V+a.2.val) = (c.val,portStart N cell edgeID c a atCell) := by
  subst c
  exact placement a

/-- Two distinct surviving free words in the same cell have disjoint
ordered intervals in the actual external slab. -/
theorem port_before {c : Fin C} {a b : FreeBlock R V} (ha : cell (N.attach a) = c)
    (hb : cell (N.attach b) = c) (order : (finProdFinEquiv a).val < (finProdFinEquiv b).val) :
    portStart N cell edgeID c a ha+g ≤ portStart N cell edgeID c b hb := by
  let left : Supplied N cell c := .inr ⟨a,ha⟩
  let right : Supplied N cell c := .inr ⟨b,hb⟩
  have ids : suppliedRow N cell c edgeID ord left < suppliedRow N cell c edgeID ord right := by
    change (m+m)+(finProdFinEquiv a).val < (m+m)+(finProdFinEquiv b).val
    omega
  exact end_le_start (suppliedRow N cell c edgeID ord) (suppliedWidth N cell c) ids

include placement in
/-- Relate the actual directory record to the original team's physical tile,
including both the clipped extent and the dense supplied start in its final cell. -/
theorem located_live (hg : 0 < g) (room : r*(2*w+R*link) ≤ V*g)
    (supplied base : ℕ → ℕ) (u : Fin (R+1)) (p : Fin r) (f : Fin 2) (k : Fin (w/g+2))
    {q : Quad} (h : live supplied base ((dir).liveRow lp u p f k) = some q) :
    let a := fieldStart r w R link p f
    let sl := slice a w g k
    ∃ site : Fin V, site.val = sl.1/g ∧ q.cell = (cell (N.attach (u,site))).val ∧
      q.start = portStart N cell edgeID _ (u,site) rfl + sl.1%g ∧ q.width = sl.2 ∧
      0 < sl.2 ∧ sl.1%g+sl.2 ≤ g := by
  let a := fieldStart r w R link p f
  let sl := slice a w g k
  let j := a/g+k.val
  have code : (dir).liveRow lp u p f k =
      ⟨u,p,f,sl.1-a,(lp (u.val*V+j)).1,(lp (u.val*V+j)).2+(sl.1-j*g),sl.2⟩ := by
    simp [Layout.liveRow,Layout.stride,freeDirectory,fieldStart,sl,j,a]
  rw [code] at h
  unfold live at h
  split at h
  next yes =>
    have pos : 0 < sl.2 := yes.2
    have hh := slice_bounds (a := a) (k := k.val) pos
    have left : j*g ≤ sl.1 := hh.2.2.1
    have right : sl.1+sl.2 ≤ j*g+g := by simpa [j,Nat.succ_mul] using hh.2.2.2
    have block : sl.1/g = j := quotient hg left (by omega)
    have index : j < V := by
      have e := (slice_bounds (a := a) (k := k.val) pos).2.1.trans (field_end p f)
      have cap := (Nat.mul_le_mul_right (2*w+R*link) p.isLt).trans room
      have last : sl.1+sl.2 ≤ V*g := e.trans cap
      have : j*g < V*g := by omega
      exact Nat.lt_of_mul_lt_mul_right this
    let site : Fin V := ⟨j,index⟩
    have address := placement (u,site)
    have x : sl.1-j*g = sl.1%g := by
      have hx := Nat.mod_add_div sl.1 g
      rw [block,Nat.mul_comm g j] at hx
      omega
    have spanRoom : sl.1%g+sl.2 ≤ g := by
      have hx := Nat.mod_add_div sl.1 g
      rw [block,Nat.mul_comm g j] at hx
      omega
    obtain rfl := Option.some.inj h
    exact ⟨site,block.symm,congrArg Prod.fst address,by rw [congrArg Prod.snd address,x]; rfl,
      rfl,pos,spanRoom⟩
  next no => simp at h

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end
