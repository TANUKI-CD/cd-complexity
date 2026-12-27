-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalRecoveredBootVisitCharges
import OAI.Computability.BorderVNP.DiagonalIssuedChargeDomains
import OAI.Computability.BorderVNP.DiagonalRoutedOriginalOwnerWords
import OAI.Computability.BorderVNP.CubeScatterReturnedPadding
import OAI.Computability.BorderVNP.CubeScatterReturnedPaddingFamily
import OAI.Computability.BorderVNP.FragmentDirectoryInputArena
import OAI.Computability.BorderVNP.DiagonalReturnedWriterReportFrame
import OAI.Computability.BorderVNP.DiagonalIssuedProfileHeader
import OAI.Computability.BorderVNP.DiagonalSignedReportFragmentHeader
import OAI.Computability.BorderVNP.DiagonalReportEmissionOwners
import OAI.Computability.BorderVNP.DiagonalTallyAllocatedInputsBundle
import OAI.Computability.BorderVNP.DiagonalAdmittedSourceCuts
import OAI.Computability.BorderVNP.DiagonalCanonicalReportDirectory
import OAI.Computability.BorderVNP.DiagonalRoutedReportCutSupport
import OAI.Computability.BorderVNP.DiagonalCalendarFundedReportIntervals
import OAI.Computability.BorderVNP.CubeRouteCompletedPreparation
import OAI.Computability.BorderVNP.RoutingISASignedPrepReportDirectory
import OAI.Computability.BorderVNP.DiagonalSignedReceivedSupplyRoom

set_option cleanup.letToHave false
set_option Elab.async true

-- OAI/Computability/BorderVNP/DiagonalRecoveredIssuedPost.lean
section

/-! # The original boot charges from front and post on the registered route -/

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

local_atom "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

local_atom "Bare" =>
  ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id))
local_atom "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
local_atom "decode" => (decoder.bare Route Report routed).val



open RoutingISA.Evaluator.ScheduleClock RoutingISA.SignedTaskArena

variable (task : SignedTaskArena.Layout) (A : StartupArena) (cost : PhaseCharges)
    (entryWords indexBits tallyDim subt P L₀ F H : ℕ)
set_option cleanup.letToHave false in
set_option maxHeartbeats 1500000 in
include decoder in
/-- The original route inverse recovers all charges on every bare tuple
directly from the front and post families on that same issued field. -/
theorem PreparedHistoryDecoder.bareChargesOfPost
    (post : AllIssuedPost id B routed task A cost entryWords indexBits tallyDim subt P L₀ F H)
    (front : AllIssuedFront id B routed cost) :
    AllBootChargedVisits B id cost task A entryWords indexBits tallyDim subt P L₀ F H := by
  have combined := post.withFront front
  unfold AllIssuedChargedVisits at combined
  exact decoder.chargedVisitsFromIssued routed task A cost entryWords indexBits tallyDim subt P L₀ F H combined

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalProfilePostBootCharge.lean
section

/-! # The original boot clock from the observed profile and nominal post -/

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

local_atom "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

local_atom "Bare" =>
  ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id))
local_atom "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
local_atom "decode" => (decoder.bare Route Report routed).val



open RoutingISA.Evaluator.ScheduleClock RoutingISA.SignedTaskArena

variable (task : SignedTaskArena.Layout) (A : StartupArena) (cost : PhaseCharges)
    (entryWords indexBits tallyDim subt P L₀ F H : ℕ)
local notation3 (prettyPrint := false) "frontCost(" x "," a "," u ")" =>
  let team := B x
  let v := PinStart.visits id (fun i => (team i).start) (a u)
  (team u).used+traceCost ((team u).pins (a u).1).val.1+
    traceCost v.profile.val.1+traceCost v.routing.val.1

set_option cleanup.letToHave false in
set_option maxHeartbeats 1700000 in
include decoder in
/-- On each original issued field, pay the front with its own observed
header and decoded history; transport that charge and the post back to the
same original bare tuple. -/
theorem PreparedHistoryDecoder.bareChargesFromMeasuredProfile
    (post : AllIssuedPost id B routed task A cost entryWords indexBits tallyDim subt P L₀ F H)
    (profile : ∀ (h : Hist) (p : Fields) (x : {e // PositiveExterior G args pin w e}),
      (∀ c, JointHeader.observed L x.val c = p.bits) → code h = p.profile →
      ∀ (a : PinStart.JointPrefix id (fun i => (B x i).start)) (u : Fin (R+1)),
        frontCost(x,a,u) ≤ cost.core + cost.before) :
    AllBootChargedVisits B id cost task A entryWords indexBits tallyDim subt P L₀ F H := by
  apply decoder.bareChargesOfPost routed task A cost entryWords indexBits tallyDim subt P L₀ F H post
  unfold AllIssuedFront
  intro f z starts u
  exact routedBareTuple.prefixEarly (B:=B) (cost:=cost) routed profile f u

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorReturnedControlEntry.lean
section

/-! # All four control stages on one recovered evaluator memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator Evaluator
open BorderVNP.Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open NativeIntervals HostAddress VPVNP.MotifBase

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

variable {dim sites ports cellBits lenBits geometryBits J A geoOrigin m : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
variable (N : Network dim P bits) (cell : N.Site → Fin ar.cells) (aux : N.Site → ℕ)
variable (siteID : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin ar.cables) (portID : P ↪ Fin ports)
variable (geoFields : Fields sites ar.cables ports ar.cells cellBits lenBits geometryBits σ) {x : σ → Bool}
variable {old : Fin J → Fin sites} {live : Fin A → Fin ports}
variable (il : NativeIntervals.Layout) (previous dir : ℕ → ℕ) {ord : N.CrossingEdge cell ≃ Fin m}
variable {row : Fin m ↪o Fin il.count} {label : Fin ar.cells → Label (ar.n+1) ar.header.d} {hz : ar.header.d^(ar.n+1)=il.alphabet}
variable (rows : PhysicalRows N cell il previous ord row Fin.valEmbedding label (productCode ar.n ar.header.d il.alphabet hz))
variable (interval : il.Image previous il.count dir)
variable (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
  (crossWidth N cell ∘ ord.symm) u ≤ ar.header.blocks*(ar.h*ar.b))

include rows interval cap in
/-- The actual returned owned memory is the input of the native four-program
control suffix. Its padding and copy operands come from the same authentic
history. The signed control and stable-sort words refer to the directory
producer's memory, before the data, shared and private packet writers. -/
theorem SharedWriters.returned_control_entry (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q) (u : Fin (R+1))
    {controls broadcast width : ℕ} {rr rt : Bank w} {initial last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory ar.n width (H u).pub (H u).macros rr initial es rt last)
    (ready : DataReady (H u).pub W.dataInput)
    (records : (DataWriter.layout (readings (H u).pub) (readings W.dataInput)).output=ar.records)
    (source : src u=readings W.sharedInput)
    (fit : il.Fits w previous) (fields : il.Fields previous) (atFrame : il.frame=readings (H u).pub 0)
    (space : HostScatter.CableColumns ar il.frame il previous) (widths : il.widths=ar.widthBase)
    (low : ∀ z<ar.publicBase, dir z=readings initial z)
    (entry : NativeEntry ar il.frame controls decl.1 R (LocalRow.powerHeaderImage ar broadcast dir) (readings initial) (readings W.dataInput))
    (fixed : CubeAllocation.HostPointers ar il.frame (readings initial))
    (rep : Represents N cell aux siteID edgeID portID geoFields x) (codes : ∀ c, (geoFields.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^geometryBits)
    (supplyRoom : ∀ c, suppliedSize N cell c ≤ ar.cellStride) {geometry : ℕ → ℕ}
    (header : Header il.frame geoOrigin ar.cables ar.cells J (readings initial)) (image : Image geoFields old live x geoOrigin geometry)
    (previousGeo : ∀ z, geoOrigin ≤ z → z<geoOrigin+5*ar.cables → readings initial z=geometry z)
    (start : il.frame+112 ≤ geoOrigin) (before : geoOrigin+5*ar.cables ≤ ar.header.header)
    (task : SignedTaskArena.Layout) (arena : task.cube=ar)
    {offsets control liveBase portsCount bundles bankBits : ℕ}
    (bundleOwner : Fin bundles → Fin task.cube.cells) (bundleHeader : Fin bundles → Packing.BottomReports.BundleHeader)
    (openFields : task.OpenFields u.val il.frame offsets control liveBase portsCount bundles (readings W.dataInput))
    (controlWords : ∀ j : Fin 37, readings W.dataInput (control+j.val)=task.controls j.val)
    (openRoom : task.OpenRoom il.frame offsets control liveBase portsCount bundles (2^bankBits) w)
    (bank : task.p.bundleInverse=task.p.bundlePayload+2^bankBits)
    (sort : Packing.BottomReports.BundleSort.SectionSpec openRoom.markers bundleOwner bundleHeader (readings W.dataInput) task.p.bundlePayload)
    (first : il.frame+112 ≤ control) (payload : control ≤ task.p.bundlePayload) :
    let program := task.openInputs u.val il.frame offsets control liveBase portsCount bundles bankBits bundleOwner bundleHeader
    let frame := readings (F.pub u) 0
    let mem := readings (F.output u)
    Padding.Returned ar decl.1 group u frame w mem (fun k => dir (il.widths+k)) ∧
      OpenSuffix.Ready program frame mem w ∧ OpenSuffix.Placement program ar task.before frame mem := by
  subst ar
  intro program frame mem
  have base : frame=il.frame := (congrFun (congrArg readings (handoff.pub u)) 0).trans atFrame.symm
  have room := handoff.room u
  have chunk : 0 < task.cube.h*task.cube.b := by
    by_contra! zero
    have positive := room.payload
    simp [Nat.eq_zero_of_le_zero zero] at positive
  obtain ⟨keep,host⟩ := writer.returned_host_ready N cell aux siteID edgeID portID geoFields il previous dir rows interval cap
    symbols handoff receipt u W ready records source fit fields atFrame space widths low entry fixed rep codes fieldRoom supplyRoom
    header image previousGeo start before room.alphabet chunk room.stopFit
  have pad := writer.returned_padding N cell il previous dir rows interval cap symbols handoff receipt u W ready records
    source fit fields atFrame space widths low entry fixed
  have written := keep.from_written entry.low
  change Padding.Returned task.cube decl.1 group u frame w mem _ at pad
  change CubeAllocation.HostRetention task.cube frame (readings W.dataInput) (readings W.dataInput) mem at written
  change CubeAllocation.HostReady task.cube frame mem w at host
  rw [base] at pad written host ⊢
  exact ⟨pad,task.owned_open_ready bundleOwner bundleHeader written host openFields controlWords openRoom bank sort first payload pad.header pad.fits⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorPhysicalControlReturns.lean
section

/-! # Simultaneous control returns on the genuine received evaluator state -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator Evaluator
open BorderVNP.Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open NativeIntervals HostAddress VPVNP.MotifBase

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

variable {dim sites ports cellBits lenBits geometryBits J A geoOrigin m : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
variable (N : Network dim P bits) (cell : N.Site → Fin ar.cells) (aux : N.Site → ℕ)
variable (siteID : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin ar.cables) (portID : P ↪ Fin ports)
variable (geoFields : Fields sites ar.cables ports ar.cells cellBits lenBits geometryBits σ) {x : σ → Bool}
variable {old : Fin J → Fin sites} {live : Fin A → Fin ports}
variable (il : NativeIntervals.Layout) (previous dir : Fin (R+1) → ℕ → ℕ) {ord : N.CrossingEdge cell ≃ Fin m}
variable {row : Fin (R+1) → Fin m ↪o Fin il.count} {label : Fin ar.cells → Label (ar.n+1) ar.header.d}
variable {hz : ar.header.d^(ar.n+1)=il.alphabet}
variable (rows : ∀ u, PhysicalRows N cell il (previous u) ord (row u) Fin.valEmbedding label (productCode ar.n ar.header.d il.alphabet hz))
variable (interval : ∀ u, il.Image (previous u) il.count (dir u))
variable (cap : ∀ v, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
  (crossWidth N cell ∘ ord.symm) v ≤ ar.header.blocks*(ar.h*ar.b))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
include rows interval cap in
/-- The four deterministic stages return simultaneously from the recovered
selector and endpoint assignment exactly when both padding pins vanish at
every unused physical slot. The witness consists of the real team traces,
register banks and complete memories passed to the private report program.
Its control inputs are derived here from the earlier routing and profile
producer words on the same native execution. -/
theorem SharedWriters.controls_iff_pins (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q)
    {controls broadcast width : ℕ} {rr rt : Fin (R+1) → Bank w} {initial last : Fin (R+1) → Memory w}
    {es : Fin (R+1) → List (TeamRAM.Event w)}
    (W : ∀ u, WriterHistory ar.n width (H u).pub (H u).macros (rr u) (initial u) (es u) (rt u) (last u))
    (ready : ∀ u, DataReady (H u).pub (W u).dataInput)
    (records : ∀ u, (DataWriter.layout (readings (H u).pub) (readings (W u).dataInput)).output=ar.records)
    (source : ∀ u, src u=readings (W u).sharedInput)
    (fit : ∀ u, il.Fits w (previous u)) (fields : ∀ u, il.Fields (previous u)) (atFrame : ∀ u, il.frame=readings (H u).pub 0)
    (space : ∀ u, HostScatter.CableColumns ar il.frame il (previous u)) (widths : il.widths=ar.widthBase)
    (low : ∀ u z, z<ar.publicBase → dir u z=readings (initial u) z)
    (entry : ∀ u, NativeEntry ar il.frame controls decl.1 R (LocalRow.powerHeaderImage ar broadcast (dir u))
      (readings (initial u)) (readings (W u).dataInput))
    (fixed : ∀ u, CubeAllocation.HostPointers ar il.frame (readings (initial u)))
    (rep : Represents N cell aux siteID edgeID portID geoFields x) (codes : ∀ c, (geoFields.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^geometryBits)
    (supplyRoom : ∀ c, suppliedSize N cell c ≤ ar.cellStride) {geometry : Fin (R+1) → ℕ → ℕ}
    (header : ∀ u, Header il.frame geoOrigin ar.cables ar.cells J (readings (initial u)))
    (image : ∀ u, Image geoFields old live x geoOrigin (geometry u))
    (previousGeo : ∀ u z, geoOrigin ≤ z → z<geoOrigin+5*ar.cables → readings (initial u) z=geometry u z)
    (start : il.frame+112 ≤ geoOrigin) (before : geoOrigin+5*ar.cables ≤ ar.header.header)
    (task : SignedTaskArena.Layout) (arena : task.cube=ar)
    {offsets control liveBase portsCount bundles bankBits : ℕ}
    (bundleOwner : Fin bundles → Fin task.cube.cells) (bundleHeader : Fin (R+1) → Fin bundles → Packing.BottomReports.BundleHeader)
    (openFields : ∀ u, task.OpenFields u.val il.frame offsets control liveBase portsCount bundles (readings (W u).dataInput))
    (controlWords : ∀ u (j : Fin 37), readings (W u).dataInput (control+j.val)=task.controls j.val)
    (openRoom : task.OpenRoom il.frame offsets control liveBase portsCount bundles (2^bankBits) w)
    (bank : task.p.bundleInverse=task.p.bundlePayload+2^bankBits)
    (sort : ∀ u, BottomReports.BundleSort.SectionSpec openRoom.markers bundleOwner (bundleHeader u) (readings (W u).dataInput) task.p.bundlePayload)
    (first : il.frame+112 ≤ control) (payload : control ≤ task.p.bundlePayload) :
    let program := fun u : Fin (R+1) => task.openInputs u.val il.frame offsets control liveBase portsCount bundles bankBits bundleOwner (bundleHeader u)
    OpenSuffix.ControlFamily program F.pub F.macros F.finalRegs F.output
      (∀ slot ∉ Set.range (packedSlotEmbedding N cell ord label ar.header.blocks (ar.h*ar.b) cap),
        readEnd (fun z => lookup q.2 (.inl z)) (demands q.2) false slot=false ∧
        readEnd (fun z => lookup q.2 (.inl z)) (demands q.2) true slot=false) := by
  intro program
  have localData (u : Fin (R+1)) := writer.returned_control_entry N cell aux siteID edgeID portID geoFields il (previous u) (dir u)
    (rows u) (interval u) cap symbols handoff receipt u (W u) (ready u) (records u) (source u) (fit u) (fields u) (atFrame u)
    (space u) widths (low u) (entry u) (fixed u) rep codes fieldRoom supplyRoom (header u) (image u) (previousGeo u) start before
    task arena bundleOwner (bundleHeader u) (openFields u) (controlWords u) openRoom bank (sort u) first payload
  obtain ⟨banks,headers⟩ := receipt.padding_family rows interval (fun u => (localData u).1) anchor
  apply OpenSuffix.ControlFamily.of_ready (fun u => (localData u).2.1)
  exact OpenSuffix.team_returns_iff_pins (rows anchor) (interval anchor) cap program F.pub F.macros F.finalRegs F.output
    (fun u => (localData u).2.1) banks headers

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenPaddingControls.lean
section

/-! # Checking physical endpoint padding after the frozen signed packet is read -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube Physical Scatter TeamRows DiagonalTallyPacketEmit FiniteEvaluator Evaluator
open BorderVNP.Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open NativeIntervals HostAddress VPVNP.MotifBase Diagonal.ExternalSew
open BottomReports BundleSort Diagonal.ExternalSew.FieldExport

/-- The state supplied to a team's first control scan after its real
owned return. Its immutable low words still come from the entered directory. -/
structure FrozenControlEntry (task : SignedTaskArena.Layout) (prog : OpenSuffix.Inputs)
    (base actual control offsets w : ℕ) (supplied : Fin task.cube.cells → ℕ) (entry output : ℕ → ℕ) : Prop where
  frame : actual=base
  frameEnd : base+112≤control
  ready : OpenSuffix.Ready prog actual output w
  placement : OpenSuffix.Placement prog task.cube task.before base output
  retained : CubeAllocation.HostRetention task.cube base entry entry output
  controlWord : output (base+92)=control
  controls : ∀ j : Fin 37, output (control+j.val)=task.controls j.val
  receive : ∀ c, output (offsets+2*task.cube.cables+c.val)=supplied c

/-- The same physical writer before and after its owned return. The low
report counts and original opener operands are read from the writer input. -/
structure FrozenControlReadback (task : SignedTaskArena.Layout) (prog : OpenSuffix.Inputs)
    (team base actual control offsets live ports bundles count w : ℕ) (supplied : Fin task.cube.cells → ℕ)
    (entry output : ℕ → ℕ) : Prop where
  owned : FrozenControlEntry task prog base actual control offsets w supplied entry output
  fields : task.OpenFields team base offsets control live ports bundles entry
  controlWords : ∀ j : Fin 37,entry (control+j.val)=task.controls j.val
  rows : entry (base+9) ≤ count
  cells : entry (base+11)=task.cube.cells

/-- Read the report descriptors, zero address and parameter count at the owned
output after their actual predecessor supplied the three signed frame words. -/
theorem FrozenControlEntry.report_inputs {task : SignedTaskArena.Layout} {prog : OpenSuffix.Inputs}
    {base actual control offsets w : ℕ} {supplied entry output}
    (h : FrozenControlEntry task prog base actual control offsets w supplied entry output)
    (data : entry (base+44)=task.after.descriptors ∧ entry (base+81)=task.cube.stop ∧
      entry (base+95)=task.p.parameters) :
    output (base+44)=task.after.descriptors ∧ output (base+81)=task.cube.stop ∧ output (base+95)=task.p.parameters := by
  have copy (j : ℕ) (hj : j<112) (n13 : j≠13) (n46 : j≠46) : output (base+j)=entry (base+j) :=
    h.retained.lower _ (by have := h.retained.primary; omega) (by omega) (by omega)
  exact ⟨(copy 44 (by decide) (by decide) (by decide)).trans data.1,
    (copy 81 (by decide) (by decide) (by decide)).trans data.2.1,
    (copy 95 (by decide) (by decide) (by decide)).trans data.2.2⟩

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    (task : SignedTaskArena.Layout)
    {decl : LengthDeclaration task.cube.n task.cube.header.d} {group : Fin task.cube.header.d → Fin (R+1)}
    {F : TeamRows.Returns (Fin (R+1)) task.cube w}
    {owners : (Packet task.cube.n task.cube.header.d task.cube.header.blocks → Selector task.cube.n task.cube.K task.cube.h) →
      Fin task.cube.header.d → Fin (R+1)}
    {template : Frame} {id : TableEntry task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s → ℕ} {count : ℕ}

variable {dim sites ports cellBits lenBits geometryBits geoOrigin m next gap bankBits reportWidth broadcast : ℕ}
    {P : Type} {σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin ports)
    (fields : Fields sites task.cube.cables ports task.cube.cells cellBits lenBits geometryBits σ) (x : σ → Bool)
    (original : Fin D.entries → N.Site) (live : Fin (D.teams*D.sites) → P)
    (shape : Fin D.entries → BottomReports.BundleSort.Shape) (valid : VPVNP.VerifierNetwork.Frame σ Unit)
    (il : NativeIntervals.Layout) (previous dir : Fin (R+1) → ℕ → ℕ)
    {ord : N.CrossingEdge cell ≃ Fin m} {row : Fin (R+1) → Fin m ↪o Fin il.count}
    {label : Fin task.cube.cells → Label (task.cube.n+1) task.cube.header.d}
    {hz : task.cube.header.d^(task.cube.n+1)=il.alphabet}
    (rows : ∀ u, PhysicalRows N cell il (previous u) ord (row u) Fin.valEmbedding label
      (productCode task.cube.n task.cube.header.d il.alphabet hz))
    (interval : ∀ u, il.Image (previous u) il.count (dir u))
    (packing : ∀ v, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
      (crossWidth N cell ∘ ord.symm) v ≤ task.cube.header.blocks*(task.cube.h*task.cube.b))

local_atom "tables" => bases geoOrigin task.cube.cables task.cube.cells D.entries
local_atom "ctrl" => controlsBase geoOrigin task.cube.cables task.cube.cells D.entries (D.teams*D.sites)
local_atom "plan" => privateLayout il.frame geoOrigin task.cube.cables task.cube.cells D.entries D.description gap
local_atom "banks" => task.cube.cellWriter il.frame ctrl decl.1
local_atom "old" => siteID ∘ original
local_atom "headers" => geometryHeaders fields old D.description (bankConfig banks gap valid) shape

variable (profile placed : Fin (R+1) → Memory w)
local notation3 (prettyPrint := false) "published(" u ")" => Directory.ISA.publish (placed u) il.frame next (D.directory pp lp)
variable {rr rt : Fin (R+1) → Bank w} {last : Fin (R+1) → Memory w} {es : Fin (R+1) → List (TeamRAM.Event w)}
    (W : ∀ u, WriterHistory task.cube.n reportWidth (H u).pub (H u).macros (rr u)
      (Directory.ISA.publish (placed u) il.frame next (D.directory pp lp)) (es u) (rt u) (last u))
local notation3 (prettyPrint := false) "bundle(" u ")" => fun i : Fin D.entries =>
  geometryHeader (Retains.id N) siteID fields (x:=x) plan (readings (W u).dataInput) task.cube.hostDirectory original i
    (shape i).copies (shape i).fine (shape i).incoming (shape i).cap


variable (valuation : Fin (R+1) → σ → Bool) (entryMem : Fin (R+1) → Memory w)
    (actualWriters : ∀ u, WriterHistory task.cube.n reportWidth (H u).pub (H u).macros (rr u)
      (entryMem u) (es u) (rt u) (last u))

local notation3 (prettyPrint := false) "actualBundle(" u ")" => fun i : Fin D.entries =>
  geometryHeader (Retains.id N) siteID fields (x:=valuation u) plan (readings (actualWriters u).dataInput)
    task.cube.hostDirectory original i (shape i).copies (shape i).fine (shape i).incoming (shape i).cap

set_option maxRecDepth 6500
set_option maxHeartbeats 1800000
include rows interval in
/-- On an actual returned cube assignment the published placement and the
two physical sort arrays supply all preconditions of the host, bundle and
control writers after the endpoint test. The resulting family returns exactly
for packed assignments whose unused bits are zero on both sides. -/
theorem SharedWriters.frozen_control_tests_at (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) task.cube.header.blocks task.cube.K task.cube.h decl group)
    (handoff : OwnedHandoff f g src task.cube decl group template id count F)
    {q : NativeAssignments.Routed (b:=task.cube.b) (s:=task.cube.s) owners}
    (receipt : ObservedOwned task.cube decl group F owners (f.receivedRows g group) q)
    (entered : ∀ u, entryMem u=published(u))
    (ready : ∀ u, DataReady (H u).pub (actualWriters u).dataInput)
    (records : ∀ u, (DataWriter.layout (readings (H u).pub) (readings (actualWriters u).dataInput)).output=task.cube.records)
    (shared : ∀ u, src u=readings (actualWriters u).sharedInput)
    (fit : ∀ u, il.Fits w (previous u)) (physical : ∀ u, il.Fields (previous u)) (primary : ∀ u, il.frame=readings (H u).pub 0)
    (space : ∀ u, HostScatter.CableColumns task.cube il.frame il (previous u)) (widths : il.widths=task.cube.widthBase)
    (low : ∀ u z, z<task.cube.publicBase → dir u z=readings (published(u)) z)
    (entry : ∀ u, NativeEntry task.cube il.frame ctrl decl.1 R (LocalRow.powerHeaderImage task.cube broadcast (dir u))
      (readings (published(u))) (readings (actualWriters u).dataInput))
    (pointers : ∀ u, CubeAllocation.HostPointers task.cube il.frame (readings (published(u))))
    (rep : ∀ u, Represents N cell aux siteID edgeID portID fields (valuation u)) (codes : ∀ c, (fields.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^geometryBits)
    (cableHeader : ∀ u, Header il.frame geoOrigin task.cube.cables task.cube.cells D.entries (readings (published(u))))
    (image : ∀ u, Image fields old (portID ∘ live) (valuation u) geoOrigin (readings (profile u)))
    (room : task.OpenRoom il.frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries (2^bankBits) w)
    (nextFit : il.frame+112 ≤ next) (reserve : next+7*D.candidates ≤ geoOrigin)
    (payload : ctrl ≤ task.p.bundlePayload) (rank : task.p.bundleInverse = task.p.bundlePayload+2^bankBits)
    (ctrlFit : ∀ j : Fin 37, task.controls j.val < 2^geometryBits)
    (boot : ∀ u, task.OpenFields u.val il.frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries (readings (profile u)))
    (placement : ∀ u, (plan).Image (readings (profile u)) D.entries (readings (placed u)))
    (positive : 0<task.cube.header.d) (keysFit : task.cube.cells < 2^lenBits)
    (descFit : D.description < 2^geometryBits) (scanFit : 2^Nat.clog 2 D.entries*D.description < 2^geometryBits)
    (copies : ∀ i, (shape i).copies < 2^geometryBits)
    (strideFit : ∀ i, bottomStride ((shape i).fine+(shape i).incoming) (shape i).cap < 2^geometryBits)
    (capacity : ∀ c, suppliedSize N cell c+gap+Directory.DataSlabs.size (cell ∘ original) (fun _ => D.description) c ≤ task.cube.cellStride)
    (controls : ∀ u (j : Fin 37), readings (profile u) (ctrl+j.val)=task.controls j.val)
    (sorted : ∀ u (j : Fin (2^bankBits+2^bankBits)), readings (profile u) (task.p.bundlePayload+j.val) =
      ParseBatchSort.value (fun v => (CellPacketGeometry.geometry (source task.cube.cells bankBits headers)).eval (valuation u) (.inl (j,v)))) :
    let program := fun u : Fin (R+1) => task.openInputs u.val il.frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites)
      D.entries bankBits (cell ∘ original) (actualBundle(u))
    OpenSuffix.ControlFamily program F.pub F.macros F.finalRegs F.output
      (NativeAssignments.RoutedPins N cell owners (packedSlotEmbedding N cell ord label task.cube.header.blocks (task.cube.h*task.cube.b) packing) q) ∧
    ∀ u, FrozenControlReadback task (program u) u.val il.frame (F.pub u 0).val ctrl (tables).ends (tables).livePairs
      (D.teams*D.sites) D.entries (D.directory pp lp).length w (fun c => suppliedSize N cell c)
      (readings (actualWriters u).dataInput) (readings (F.output u)) := by
  replace entered := funext entered
  subst entryMem
  intro program
  have openAt (u : Fin (R+1)) := (entry u).open_sources_of_frozen_words task D decl.1 pp lp (Retains.id N) cell aux
    siteID edgeID portID original live fields (valuation u) shape valid (profile u) (placed u) (readings (actualWriters u).dataInput) room
    nextFit reserve payload rank ctrlFit (boot u) (placement u) positive keysFit descFit scanFit copies strideFit
    codes fieldRoom capacity (rep u) (image u) (controls u) (sorted u)
  have before : geoOrigin+5*task.cube.cables ≤ task.cube.header.header := by
    have h := room.controlEnd
    dsimp only [controlsBase,bases] at h
    omega
  have prior (u : Fin (R+1)) (z : ℕ) (lo : geoOrigin ≤ z) (hi : z<geoOrigin+5*task.cube.cables) :
      readings (published(u)) z=readings (profile u) z :=
    published_geometry pp lp (placement u) nextFit reserve z lo (by dsimp only [bases]; omega)
  have first : il.frame+112≤ctrl := by dsimp only [controlsBase,bases]; omega
  let currentBundle (u : Fin (R+1)) (i : Fin D.entries) :=
    geometryHeader (Retains.id N) siteID fields (x:=valuation u) plan (readings (actualWriters u).dataInput)
      task.cube.hostDirectory original i (shape i).copies (shape i).fine (shape i).incoming (shape i).cap
  have localData (u : Fin (R+1)) := writer.returned_control_entry N cell aux siteID edgeID portID fields il
    (previous u) (dir u) (rows u) (interval u) packing symbols handoff receipt u (actualWriters u) (ready u) (records u)
    (shared u) (fit u) (physical u) (primary u) (space u) widths (low u) (entry u) (pointers u) (rep u) codes fieldRoom
    (fun c => by have bound := capacity c; omega) (cableHeader u) (image u) (prior u) (by omega) before task rfl
    (cell ∘ original) (currentBundle u) (openAt u).1 (openAt u).2.1 room rank (openAt u).2.2 first payload
  obtain ⟨endBanks,head⟩ := receipt.padding_family rows interval (fun u => (localData u).1) anchor
  constructor
  · apply OpenSuffix.ControlFamily.of_ready (fun u => (localData u).2.1)
    exact OpenSuffix.team_returns_iff_pins (rows anchor) (interval anchor) packing program F.pub F.macros F.finalRegs
      F.output (fun u => (localData u).2.1) endBanks head
  · intro u
    have base : (F.pub u 0).val=il.frame := (congrFun (congrArg readings (handoff.pub u)) 0).trans (primary u).symm
    have native : NativeEntry task.cube (readings (H u).pub 0) ctrl decl.1 R
        (LocalRow.powerHeaderImage task.cube broadcast (dir u)) (readings (published(u))) (readings (actualWriters u).dataInput) := by
      rw [←primary u]
      exact entry u
    have countLo := (entry u).low (il.frame+9) (by have := room.controlEnd; omega)
    have cellsLo := (entry u).low (il.frame+11) (by have := room.controlEnd; omega)
    have countBound : readings (actualWriters u).dataInput (il.frame+9) ≤ (D.directory pp lp).length := by
      refine countLo.trans_le ?_
      change (Directory.ISA.publish (placed u) il.frame next (D.directory pp lp) (il.frame+9)).val ≤ _
      rw [Directory.ISA.publish,Function.update_self]
      exact Nat.mod_le ..
    refine ⟨?_,(openAt u).1,(openAt u).2.1,countBound,cellsLo.trans (cableHeader u).cells⟩
    have keep := writer.owned_host_retention symbols handoff receipt u (actualWriters u) (ready u) (records u) (shared u)
      _ native
    change CubeAllocation.HostRetention task.cube (F.pub u 0).val
      (readings (published(u))) (readings (actualWriters u).dataInput) (readings (F.output u)) at keep
    rw [base] at keep
    have preserved := keep.from_written (entry u).low
    refine ⟨base,first,(localData u).2.1,?_,preserved,?_,?_,?_⟩
    · rw [←base]
      exact (localData u).2.2
    · exact (preserved.lower _ (by have := preserved.primary; omega) (by omega) (by omega)).trans (openAt u).1.controlWord
    · intro j
      exact (preserved.lower _ (by have := room.controlEnd; omega) (by omega) (by omega)).trans ((openAt u).2.1 j)

    · intro c
      let addr := (tables).ends+2*task.cube.cables+c.val
      have upper : addr < ctrl := by
        dsimp only [addr,bases,controlsBase]
        have hc := c.isLt
        omega
      have lowAddr : il.frame+112 ≤ addr := by
        dsimp only [addr,bases]
        omega
      have earlier := (image u).published_supplied N cell aux siteID edgeID portID fields D original live pp lp
        (rep u) codes fieldRoom (placement u) nextFit reserve c
      have secondary : addr<task.cube.header.header := by have := room.controlEnd; omega
      exact ((preserved.lower addr secondary (by omega) (by omega)).trans ((entry u).low addr secondary)).trans earlier

set_option maxRecDepth 6500
set_option maxHeartbeats 1800000
include rows interval in
/-- On an actual returned cube assignment the published placement and the
two physical sort arrays supply all preconditions of the host, bundle and
control writers after the endpoint test. The resulting family returns exactly
for packed assignments whose unused bits are zero on both sides. -/
theorem SharedWriters.frozen_control_tests (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) task.cube.header.blocks task.cube.K task.cube.h decl group)
    (handoff : OwnedHandoff f g src task.cube decl group template id count F)
    {q : NativeAssignments.Routed (b:=task.cube.b) (s:=task.cube.s) owners}
    (receipt : ObservedOwned task.cube decl group F owners (f.receivedRows g group) q)
    (ready : ∀ u, DataReady (H u).pub (W u).dataInput)
    (records : ∀ u, (DataWriter.layout (readings (H u).pub) (readings (W u).dataInput)).output=task.cube.records)
    (shared : ∀ u, src u=readings (W u).sharedInput)
    (fit : ∀ u, il.Fits w (previous u)) (physical : ∀ u, il.Fields (previous u)) (primary : ∀ u, il.frame=readings (H u).pub 0)
    (space : ∀ u, HostScatter.CableColumns task.cube il.frame il (previous u)) (widths : il.widths=task.cube.widthBase)
    (low : ∀ u z, z<task.cube.publicBase → dir u z=readings (published(u)) z)
    (entry : ∀ u, NativeEntry task.cube il.frame ctrl decl.1 R (LocalRow.powerHeaderImage task.cube broadcast (dir u))
      (readings (published(u))) (readings (W u).dataInput))
    (pointers : ∀ u, CubeAllocation.HostPointers task.cube il.frame (readings (published(u))))
    (rep : Represents N cell aux siteID edgeID portID fields x) (codes : ∀ c, (fields.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^geometryBits)
    (cableHeader : ∀ u, Header il.frame geoOrigin task.cube.cables task.cube.cells D.entries (readings (published(u))))
    (image : ∀ u, Image fields old (portID ∘ live) x geoOrigin (readings (profile u)))
    (room : task.OpenRoom il.frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries (2^bankBits) w)
    (nextFit : il.frame+112 ≤ next) (reserve : next+7*D.candidates ≤ geoOrigin)
    (payload : ctrl ≤ task.p.bundlePayload) (rank : task.p.bundleInverse = task.p.bundlePayload+2^bankBits)
    (ctrlFit : ∀ j : Fin 37, task.controls j.val < 2^geometryBits)
    (boot : ∀ u, task.OpenFields u.val il.frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries (readings (profile u)))
    (placement : ∀ u, (plan).Image (readings (profile u)) D.entries (readings (placed u)))
    (positive : 0<task.cube.header.d) (keysFit : task.cube.cells < 2^lenBits)
    (descFit : D.description < 2^geometryBits) (scanFit : 2^Nat.clog 2 D.entries*D.description < 2^geometryBits)
    (copies : ∀ i, (shape i).copies < 2^geometryBits)
    (strideFit : ∀ i, bottomStride ((shape i).fine+(shape i).incoming) (shape i).cap < 2^geometryBits)
    (capacity : ∀ c, suppliedSize N cell c+gap+Directory.DataSlabs.size (cell ∘ original) (fun _ => D.description) c ≤ task.cube.cellStride)
    (controls : ∀ u (j : Fin 37), readings (profile u) (ctrl+j.val)=task.controls j.val)
    (sorted : ∀ u (j : Fin (2^bankBits+2^bankBits)), readings (profile u) (task.p.bundlePayload+j.val) =
      ParseBatchSort.value (fun v => (CellPacketGeometry.geometry (source task.cube.cells bankBits headers)).eval x (.inl (j,v)))) :
    let program := fun u : Fin (R+1) => task.openInputs u.val il.frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites)
      D.entries bankBits (cell ∘ original) (bundle(u))
    OpenSuffix.ControlFamily program F.pub F.macros F.finalRegs F.output
      (NativeAssignments.RoutedPins N cell owners (packedSlotEmbedding N cell ord label task.cube.header.blocks (task.cube.h*task.cube.b) packing) q) ∧
    ∀ u, FrozenControlEntry task (program u) il.frame (F.pub u 0).val ctrl (tables).ends w (fun c => suppliedSize N cell c)
      (readings (W u).dataInput) (readings (F.output u)) := by
  have physicalReadback := writer.frozen_control_tests_at task N cell aux siteID edgeID portID fields original live shape valid il previous
    dir rows interval packing profile placed (fun _ => x) _ W symbols handoff receipt (fun _ => rfl) ready records
    shared fit physical primary space widths low entry pointers (fun _ => rep) codes fieldRoom cableHeader image room
    nextFit reserve payload rank ctrlFit boot placement positive keysFit descFit scanFit copies strideFit capacity controls sorted
  exact ⟨physicalReadback.1,fun u => (physicalReadback.2 u).owned⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCandidateReportedFrame.lean
section

/-! # Fragment inputs preserved by the genuine owned and report returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator Packing BottomReports
open RoutingISA.Evaluator.SignedPrep FiniteEvaluator DiagonalTallyCellReports DiagonalTallyAllocation

variable {w team base ctl offsets live ports bundles b : ℕ} (t : SignedTaskArena.Layout)
    (owner : Fin bundles → Fin t.cube.cells) (headers : Fin bundles → BundleHeader)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {owned : Memory w}
    {supply : Fin t.cube.cells → ℕ} {input : ℕ → ℕ}
local_atom "H" => t.openInputs team base offsets ctl live ports bundles b owner headers
local_atom "rows" => t.controlRows team base offsets ctl live ports

/-- The report scanner changes its guess stream and private output buffers.
The original frame and the geometry control table remain readable on every
return, using the physical seed and allocation that precede the report. -/
theorem FrozenControlEntry.reported_fields
    (stage : FrozenControlEntry t H base (pub 0).val ctl offsets w supply input (readings owned))
    (fields : t.OpenFields team base offsets ctl live ports bundles input)
    (width : input (base+30)=w) (limit : input (base+14)=t.before.limit)
    (tasks : input (base+89)=(rows).tasks)
    (room : t.OpenRoom base offsets ctl live ports bundles (2^b) w)
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {desc : ℕ} {banks : CellBanks.Layout}
    (advance : Returns SignedPrep.controls pub mac s owned)
    (run : Returns prepareCellReports pub mac advance.val.2.1 advance.val.2.2)
    (seed : PreparedReportInput pub advance.val.2.2 cs q desc)
    (alloc : ReportAllocation t.before t.after banks l cs q) (bank : banks.bankStart=t.cube.cellBank) :
    (rows).Fields (readings run.val.2.2) ∧ readings run.val.2.2 (base+30)=w ∧
      readings run.val.2.2 (base+14)=t.before.limit ∧ readings run.val.2.2 (base+89)=(rows).tasks ∧
      readings run.val.2.2 (base+92)=ctl ∧ ∀ i : Fin 37, readings run.val.2.2 (ctl+i.val)=t.controls i.val := by
  have frame : l.frame=base := seed.framePointer.symm.trans stage.frame
  have openImage := ((OpenSuffix.run H stage.ready).sound advance.property).2
  have low (z : ℕ) (before : z<t.cube.header.header) (n35 : z≠base+35) (n90 : z≠base+90) : readings run.val.2.2 z=readings owned z := by
    have below := before.trans_le t.open_table_order.1
    have preserved := ScheduleClock.report_return_before_cells seed alloc run (x:=z) (bank ▸ below) (frame ▸ n35)
    have wrote := congrFun openImage z
    change _=(H).image (pub 0).val (readings owned) z at wrote
    rw [stage.frame] at wrote
    exact (congrArg Fin.val preserved).trans (wrote.trans (t.open_image_low owner headers stage.placement z below n90))
  have read (i : ℕ) (small : i<112) (a : i≠13) (b' : i≠35) (c : i≠46) (d : i≠90) :
      readings run.val.2.2 (base+i)=input (base+i) := by
    have space : base+i<t.cube.header.header := by have := stage.retained.primary; omega
    exact (low _ space (by omega) (by omega)).trans (stage.retained.lower _ space (by omega) (by omega))
  have after := fields.transfer t (m':=readings run.val.2.2) fun i hi => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    exact read i (by omega) (by omega) (by omega) (by omega) (by omega)
  have controls (j : Fin 37) : readings run.val.2.2 (ctl+j.val)=t.controls j.val := by
    have first := stage.frameEnd
    exact (low _ (by have := room.controlEnd; omega) (by omega) (by omega)).trans (stage.controls j)
  exact ⟨(after.inputs t controls).2,(read 30 (by decide) (by decide) (by decide) (by decide) (by decide)).trans width,
    (read 14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans limit,
    (read 89 (by decide) (by decide) (by decide) (by decide) (by decide)).trans tasks,after.controlWord,controls⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReachedOpenFields.lean
section

/-! # Reading the original writer frame from its own reached opening -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM BorderVNP.Cube RoutingISA RoutingISA.Evaluator Packing BottomReports
open RoutingISA.Evaluator.SignedPrep FiniteEvaluator DiagonalTallyCellReports DiagonalTallyAllocation

variable {w team base ctl offsets live ports bundles b actual : ℕ} (t : SignedTaskArena.Layout)
    (owner : Fin bundles → Fin t.cube.cells) (headers : Fin bundles → BundleHeader)
    {supply : Fin t.cube.cells → ℕ} {input out : ℕ → ℕ}
local_atom "H" => t.openInputs team base offsets ctl live ports bundles b owner headers

/-- The original writer frame has the very fields used by its returning
bundle and cell-control scans. Each such low word is retained through the
host scatter and the bundle table writes. -/
theorem FrozenControlEntry.writerOpenFields
    (stage : FrozenControlEntry t H base actual ctl offsets w supply input out) :
    t.OpenFields team base offsets ctl live ports bundles input := by
  have ready : OpenSuffix.Ready H base out w := stage.frame ▸ stage.ready
  let posted := (H).bundleImage base out
  have frameLow (i : ℕ) (small : i<112) (a13 : i≠13) (a46 : i≠46) :
      input (base+i)=posted (base+i) := by
    have top : base+i<t.cube.header.header := by have := stage.retained.primary; omega
    exact (stage.retained.lower _ top (by omega) (by omega)).symm.trans
      (t.open_bundle_low owner headers stage.placement _ (top.trans_le t.open_table_order.1)).symm
  have label (i : Fin 100) (n13 : i.val≠13) (n46 : i.val≠46) :
      input (base+i.val)=posted (base+i.val) := frameLow _ (by have := i.isLt; omega) n13 n46
  have atZero : input base=posted base := by simpa only [Nat.add_zero] using frameLow 0 (by decide) (by decide) (by decide)
  obtain ⟨cur,cellCount,banks,ends,cables,liveBase,portsCount,ctrl⟩ := ready.fields.frame
  have count : input (base+66)=bundles := by
    have top : base+66<t.cube.header.header := by have := stage.retained.primary; omega
    have dest := CubeAllocation.host_dest t.cube base out stage.placement.pointer stage.placement.bank stage.placement.ends
    have host : OpenSuffix.hostImage base out (base+66)=out (base+66) :=
      HostScatter.Layout.prefix_outside _ _ _ _ (fun i hi side own =>
        .inl ((top.trans_le t.open_table_order.1).trans_le (dest i hi side own).1))
    exact (stage.retained.lower _ top (by omega) (by omega)).symm.trans (host.symm.trans ready.bundleLoaded.2.2.1)
  refine ⟨atZero.trans cur,(label 15 (by decide) (by decide)).trans cellCount,count,
    (label 72 (by decide) (by decide)).trans banks,(label 87 (by decide) (by decide)).trans ends,
    (label 7 (by decide) (by decide)).trans cables,(label 65 (by decide) (by decide)).trans liveBase,?_,
    (label 92 (by decide) (by decide)).trans ctrl⟩
  exact (congrArg₂ Nat.mul (label 1 (by decide) (by decide)) (label 67 (by decide) (by decide))).trans portsCount

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenReportOwnerWords.lean
section

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Owner words of a returned report on the actual frozen writer -/

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyAllocation DiagonalTallyCellReports FiniteEvaluator
open TeamContraction.ProcessorSlots FragmentRows TeamContraction BorderVNP.Cube TypedTaskBuilder

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {m : Memory w}
    (V : ReportsThrough pub mac reg m) (a : SignedTaskArena.Layout)
    {R team base offsets ctl live ports bundles bits description : ℕ}
    (owner : Fin bundles → Fin a.cube.cells) (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {l : ReportLayout} {q : ReportCursor} {cs : List (ReportCell l)} {banks : CellBanks.Layout}
local_atom "head" => (pub 0).val
local_atom "H" => a.openInputs team base offsets ctl live ports bundles bits owner header
local_atom "f" => FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)
local_atom "cols" => a.controlRows team head offsets ctl live ports

/-- On this team's actual proposed report, the control pointer still addresses the frozen control vector
and every emitted owner word is the one written by the original native directory program. -/
theorem ReportsThrough.frozenNativeOwners {axis : Fin (a.cube.n+1)} {nativeControl : ℕ}
    {input original written : ℕ → ℕ} {supply : Fin a.cube.cells → ℕ}
    (native : NativeEntry a.cube base nativeControl axis R input original written)
    (who : ℕ → ℕ) (selected : ∀ c : Fin a.cube.cells,
      (a.cube.receivingOwner base axis R input c.val).val=who c.val)
    (frozen : FrozenControlEntry a H base head ctl offsets w supply written (readings m))
    (room : a.OpenRoom base offsets ctl live ports bundles (2^bits) w)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after banks l cs q) (bankStart : banks.bankStart=a.cube.cellBank)
    {fit : (f).Fits w (readings V.reports.val.2.2)} {cells : a.fragments.cells=(f).cells}
    (e : SparseEmission a f V.reports.val.2.2 fit cells) :
    readings V.reports.val.2.2 (head+92)=ctl ∧
      ∀ c : Fin a.cube.cells, (cols).owner (readings e.output) c.val=who c.val := by
  have same := frozen.frame
  subst base
  obtain ⟨_,_,image⟩ := native.image
  obtain ⟨hh,lab,gw,ow,pair,host,_,_⟩ := a.cube.writer_order
  have low := a.open_table_order
  have primary := room.primary
  have endCtl := room.controlEnd
  have afterFrame := frozen.frameEnd
  have opened := ((OpenSuffix.run _ frozen.ready).sound V.controls.property).2
  have keep (x : ℕ) (inBanks : x<a.cube.cellBank) (n35 : x≠head+35) (n90 : x≠head+90) :
      readings V.reports.val.2.2 x=readings m x := by
    have chart := seed.framePointer
    have saved := ScheduleClock.report_return_before_cells seed alloc V.reports
      (x:=x) (bankStart ▸ inBanks) (chart ▸ n35)
    exact (congrArg Fin.val saved).trans ((congrFun opened x).trans
      (a.open_image_low owner header frozen.placement x inBanks n90))
  have ptr := (keep (head+92) (by omega) (by omega) (by omega)).trans frozen.controlWord
  refine ⟨ptr,fun c => ?_⟩
  let x := a.cube.hostDirectory+2*c.val
  have hc := c.isLt
  have inside : x<a.cube.cellBank := by dsimp only [x]; omega
  have order := a.sparse_order room.cells
  have control : (f).control=ctl := ptr
  have emitted := e.original x (by rw [control]; dsimp only [x]; omega)
    (.inl (inside.trans_le (order.1.trans order.2.1)))
  have keepOwner := keep x inside (by dsimp only [x]; omega) (by dsimp only [x]; omega)
  have originalOwner := (image.hostRows c.val hc).1
  rw [Nat.mul_comm c.val 2] at originalOwner
  have table := frozen.retained.tables x (by dsimp only [x]; omega) (by dsimp only [x]; omega)
  exact emitted.trans (keepOwner.trans (table.trans (originalOwner.trans (selected c))))

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenOwnedBundleTransport.lean
section

/-! # The full original marked site at the actual owned host scatter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator
open private detOfUnsigned from OAI.Computability.BorderVNP.FiniteDiagonalCubeMeanPlan

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

open CellSparse.Packet.Source
open private host_order from OAI.Computability.BorderVNP.FiniteEvaluatorCubeHostFits

open DiagonalTallyCellReports

/-- Retain the complete original site, including every mark, tally and padding bit, across
the actual routed and owned-group runs on this receiving team. -/
theorem SharedWriters.owned_bundle_at (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q)
    (u : Fin (R+1)) (l : ReportLayout) (bundle : ReportBundle) (description : ℕ)
    (begins : ar.cellBank ≤ bundle.header.siteSlot) (ends : bundle.header.siteSlot+description ≤ ar.stop)
    (arrived : bundle.delivered l description (readings (H u).history.val.2.2)) :
    bundle.delivered l description (readings (F.output u)) := by
  have low : ar.publicBase ≤ ar.cellBank := (Nat.le_add_right ..).trans (host_order ar).2.1
  intro bit
  have inRange := bit.isLt
  have stored := writer.owned_delivery_word symbols handoff receipt u (bundle.header.siteSlot+bit.val)
    (by omega) (Or.inl (by omega))
  exact (congrArg Fin.val stored).trans (arrived bit)

end TeamContraction

namespace FiniteEvaluator.CubeAllocation

open BorderVNP.Cube RoutingISA Packing Crossing
open CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs DiagonalTallyCellReports

/-- The host scatter writes only in the supplied prefix of each actual cable endpoint.
The complete original interval in its claimed cell therefore survives, including unused
padding and all tally-sidecar positions needed by the native signed report reader. -/
theorem hostImage_bundle_at (ar : CubeArena.Layout) (frame : ℕ) (returned : ℕ → ℕ)
    {D m s n d k b J P₀ origin : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin ar.cells) (aux : N.Site → ℕ)
    (sites : N.Site ↪ Fin s) (edges : N.Edge ↪ Fin m) (ports : P ↪ Fin n)
    (F : Fields s m n ar.cells d k b σ) {x : σ → Bool} {old : Fin J → Fin s} {live : Fin P₀ → Fin n}
    (rep : Represents N cell aux sites edges ports F x) (ids : ∀ c, (F.cells c).val=c.val)
    (room : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (space : ∀ c, suppliedSize N cell c ≤ ar.cellStride)
    {geo : ℕ → ℕ} (hdr : Header frame origin m ar.cells J returned) (img : Image F old live x origin geo)
    (sectionWords : ∀ z, origin ≤ z → z < origin+5*m → returned z=geo z)
    (pointer : returned (frame+72)=ar.hostDirectory)
    (banks : ∀ c<ar.cells, returned (ar.hostDirectory+2*c+1)=ar.cellBank+c*ar.cellStride)
    (c : Fin ar.cells) (l : ReportLayout) (bundle : ReportBundle) (description : ℕ)
    (above : ar.cellBank+c.val*ar.cellStride+suppliedSize N cell c ≤ bundle.header.siteSlot)
    (inside : bundle.header.siteSlot+description ≤ ar.cellBank+c.val*ar.cellStride+ar.cellStride)
    (entry : bundle.delivered l description returned) :
    bundle.delivered l description (OpenSuffix.hostImage frame returned) := by
  let base := ar.cellBank+c.val*ar.cellStride
  let offset := bundle.header.siteSlot-base
  have low : base+suppliedSize N cell c ≤ bundle.header.siteSlot := above
  have high : bundle.header.siteSlot+description ≤ base+ar.cellStride := inside
  have address : bundle.header.siteSlot=base+offset := by dsimp only [offset]; omega
  have ends := host_ends_supplied ar frame returned N cell aux sites edges ports F rep ids room hdr img sectionWords
  intro bit
  have bfit := bit.isLt
  have avoid := host_avoids_private ar frame returned (fun v => suppliedSize N cell v) space
    pointer banks ends c (offset+bit.val) (by omega) (by omega)
  have read := HostScatter.Layout.prefix_outside (HostScatter.Layout.fromFrame frame returned) returned
    (HostScatter.Layout.fromFrame frame returned).count (base+(offset+bit.val)) avoid
  change OpenSuffix.hostImage frame returned (bundle.header.siteSlot+bit.val)=_
  rw [address, Nat.add_assoc]
  exact read.trans (by simpa only [address,Nat.add_assoc] using entry bit)

end FiniteEvaluator.CubeAllocation


namespace TeamContraction

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator Packing Crossing FiniteEvaluator
open CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs DiagonalTallyCellReports

/-- The actual data-writer, published seven-word directory and control-entry return together
transport every bit of a received original site into its physical signed report source. -/
theorem FrozenControlEntry.published_bundle_at {t : SignedTaskArena.Layout} {prog : OpenSuffix.Inputs}
    {frame current control offsets w raw gap origin : ℕ} {dir : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {profile placed out : Memory w} {input written : ℕ → ℕ} {axis : Fin (t.cube.n+1)} {R : ℕ}
    (entry : NativeEntry t.cube frame control axis R input
      (readings (Directory.ISA.publish placed frame raw (dir.directory pp lp))) written)
    {D s n d k b P₀ : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin t.cube.cells) (aux : N.Site → ℕ)
    (sites : N.Site ↪ Fin s) (edges : N.Edge ↪ Fin t.cube.cables) (ports : P ↪ Fin n)
    (F : Fields s t.cube.cables n t.cube.cells d k b σ)
    {x : σ → Bool} {old : Fin dir.entries → Fin s} {live : Fin P₀ → Fin n}
    (controlEntry : FrozenControlEntry t prog frame current control offsets w (fun c => suppliedSize N cell c) written (readings out))
    (rep : Represents N cell aux sites edges ports F x) (ids : ∀ c, (F.cells c).val=c.val)
    (room : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (space : ∀ c, suppliedSize N cell c ≤ t.cube.cellStride)
    (hdr : Header frame origin t.cube.cables t.cube.cells dir.entries (readings profile))
    (image : Image F old live x origin (readings profile))
    (placement : (privateLayout frame origin t.cube.cables t.cube.cells dir.entries dir.description gap).Image
      (readings profile) dir.entries (readings placed))
    (first : frame+112 ≤ raw) (reserve : raw+7*dir.candidates ≤ origin)
    (geoEnd : origin+5*t.cube.cables ≤ t.cube.header.header)
    (l : ReportLayout) (bundle : ReportBundle) (c : Fin t.cube.cells)
    (above : t.cube.cellBank+c.val*t.cube.cellStride+suppliedSize N cell c ≤ bundle.header.siteSlot)
    (inside : bundle.header.siteSlot+dir.description ≤ t.cube.cellBank+c.val*t.cube.cellStride+t.cube.cellStride)
    (arrived : bundle.delivered l dir.description (readings out)) :
    bundle.delivered l dir.description (OpenSuffix.hostImage frame (readings out)) := by
  have kept : CubeAllocation.HostRetention t.cube frame
      (readings (Directory.ISA.publish placed frame raw (dir.directory pp lp))) written (readings out) :=
    ⟨controlEntry.retained.primary,
      fun z hi ne13 ne46 => (controlEntry.retained.lower z hi ne13 ne46).trans (entry.low z hi),
      controlEntry.retained.tables⟩
  have last := kept.header (published_routing_header pp lp placement hdr first reserve)
  apply CubeAllocation.hostImage_bundle_at t.cube frame (readings out) N cell aux sites edges ports F
    rep ids room space last image _ controlEntry.placement.pointer controlEntry.placement.bank c l bundle dir.description
    above inside arrived
  intro z lo hi
  exact (kept.geometry (by omega) z lo (hi.trans_le geoEnd)).trans
    (published_cable_words pp lp placement first reserve z lo hi)

end TeamContraction


namespace RoutingISA.Evaluator.SignedPrep

open DiagonalTallyCellReports DiagonalTallyCellReports.ReportDirectory

/-- Membership of an actual visited original bundle identifies its true receiving team,
also after changing report use flags, tally digits, or physical layout indices. -/
theorem SameReportCells.source_owner {l l' : ReportLayout} {C J : ℕ}
    {cs : List (ReportCell l)} {host : Fin J → Fin C} {payload : Fin J → ReportBundle}
    {team : ℕ} {who bank supply privateWidth : ℕ → ℕ} {digits : ℕ → Fin l'.gadgets → Fin l'.countWidth → Bool}
    (same : SameReportCells cs (sourceCells l' host payload team who bank supply privateWidth digits))
    (j : Fin J) (visited : ∃ c∈cs, (host j).val=c.number) : who (host j).val=team := by
  obtain ⟨c,inList,atCell⟩ := visited
  have member : (host j).val ∈ cs.map ReportCell.number :=
    List.mem_map.mpr ⟨c,inList,atCell.symm⟩
  rw [same.numbers] at member
  obtain ⟨row,arrived,num⟩ := List.mem_map.mp member
  obtain ⟨i,own,rfl⟩ := List.mem_map.mp arrived
  change i=(host j).val at num
  exact num ▸ of_decide_eq_true (List.mem_filter.mp own).2

end RoutingISA.Evaluator.SignedPrep

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator
open private detOfUnsigned from OAI.Computability.BorderVNP.FiniteDiagonalCubeMeanPlan

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

open DiagonalTallyCellReports DiagonalTallyCellReports.ReportDirectory RoutingISA.Evaluator.SignedPrep

/-- Each actually visited site uses the delivery to its own routed team. The membership
test is read from the computed signed report directory, and the protected memory word
comes from the return on that same team for every original descriptor bit. -/
theorem SharedWriters.owned_report_deliveries (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q)
    (u : Fin (R+1)) {l l' : ReportLayout} {J : ℕ} (description : ℕ) (host : Fin J → Fin ar.cells)
    (packets : Fin J → ReportBundle) {rows : List (ReportCell l)} {templatePackets : Fin J → ReportBundle}
    {who bank supply privateWidth : ℕ → ℕ} {digits : ℕ → Fin l'.gadgets → Fin l'.countWidth → Bool}
    (same : SameReportCells rows (sourceCells l' host templatePackets u.val who bank supply privateWidth digits))
    (ownerAt : ∀ c : Fin ar.cells, who c.val=(owner c.val).val)
    (begins : ∀ j, ar.cellBank ≤ (packets j).header.siteSlot)
    (ends : ∀ j, (packets j).header.siteSlot+description ≤ ar.stop)
    (delivered : ∀ j, (packets j).delivered l description (readings (H (owner (host j).val)).history.val.2.2)) :
    ∀ j, (∃ c∈rows, (host j).val=c.number) →
      (packets j).delivered l description (readings (F.output u)) := by
  intro j visited
  have atTeam : owner (host j).val=u := Fin.ext ((ownerAt _).symm.trans (same.source_owner j visited))
  have arrived := delivered j
  rw [atTeam] at arrived
  exact writer.owned_bundle_at symbols handoff receipt u l (packets j) description (begins j) (ends j) arrived

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalOriginalReportDelivery.lean
section

/-! # Complete received original reports on the actual owned control entry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Crossing Packing CellAddresses DiagonalTallyCellReports RoutingISA

/-- All marked words in the routed receiving cell, their physical bank bounds, and the
room for interpreting the header, original factors and native tally sidecar. -/
structure OriginalReportDelivery {D C w teams : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (t : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits)
    (cell : N.Site → Fin C) (hosts : Fin dir.entries → N.Site) (owner : ℕ → Fin teams)
    (issued : Fin teams → Memory w) (report : ReportLayout) (packets : Fin dir.entries → ReportBundle) : Prop where
  cells : C=t.cube.cells
  words : ∀ j, (packets j).delivered report dir.description (readings (issued (owner (cell (hosts j)).val)))
  supplied : ∀ c, suppliedSize N cell c ≤ t.cube.cellStride
  lower : ∀ j, t.cube.cellBank+(cell (hosts j)).val*t.cube.cellStride+suppliedSize N cell (cell (hosts j)) ≤
    (packets j).header.siteSlot
  upper : ∀ j, (packets j).header.siteSlot+dir.description ≤
    t.cube.cellBank+(cell (hosts j)).val*t.cube.cellStride+t.cube.cellStride
  site : ∀ j, (packets j).SiteRoom report w dir.description

/-- Transport the public enumeration to the cube parameter's definitionally indexed cell
type. This preserves the exact numeric addresses and works with controls indexed by the
allocator even when equality of the two rounded cover counts uses a depth equation. -/
theorem OriginalReportDelivery.onCube {D C w teams : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {t : SignedTaskArena.Layout} {dir : Directory.Layout} {N : Network D P bits} {cell : N.Site → Fin C}
    {hosts : Fin dir.entries → N.Site} {owner : ℕ → Fin teams} {issued : Fin teams → Memory w}
    {report : ReportLayout} {packets : Fin dir.entries → ReportBundle}
    (original : OriginalReportDelivery t dir N cell hosts owner issued report packets) :
    OriginalReportDelivery t dir N (Fin.cast original.cells ∘ cell) hosts owner issued report packets := by
  have h := original.cells
  subst C
  exact original

open VPVNP Diagonal.Layout RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator CellAddressCircuit CellAddressPhysical RoutingOutputs
open DiagonalTallyCellReports.ReportDirectory RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open private detOfUnsigned from OAI.Computability.BorderVNP.FiniteDiagonalCubeMeanPlan

variable {R r time pins link inner n w : ℕ} {Edge : Type} {G : Wiring R r time pins link inner n Edge}
variable {pin : Fin pins → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {dir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)}
variable {H : Fin (R+1) → TeamHistory w} {layout : Fin (R+1) → Pins.Layout}
variable {t : SignedTaskArena.Layout}
variable {issuedDir : Packing.Directory.Layout} {issuedPP issuedLP : ℕ → ℕ × ℕ} {start stride : ℕ}
variable {f : ReturnedDelivery G pin ext L issuedDir issuedPP issuedLP owner start stride H layout}
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {decl : LengthDeclaration t.cube.n t.cube.header.d}
variable {group : Fin t.cube.header.d → Fin (R+1)} {result : TeamRows.Returns (Fin (R+1)) t.cube w}
variable {owners : (Packet t.cube.n t.cube.header.d t.cube.header.blocks → Selector t.cube.n t.cube.K t.cube.h) →
  Fin t.cube.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry t.cube.n t.cube.b t.cube.h t.cube.K t.cube.s → ℕ} {count : ℕ}

/-- The marked-report premise of the actual returned report builder. A visited row's
receiving team is determined by the checked source directory, and the host scatter on
that execution changes only the supplied data before the indicated original report. -/
theorem OriginalReportDelivery.hostImage {D C : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} {cell : N.Site → Fin C} {hosts : Fin dir.entries → N.Site}
    {report : ReportLayout} {packets : Fin dir.entries → ReportBundle}
    (original : OriginalReportDelivery t dir N cell hosts owner (fun u => (H u).history.val.2.2) report packets)
    (u : Fin (R+1)) (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) t.cube.header.blocks t.cube.K t.cube.h decl group)
    (handoff : OwnedHandoff f g src t.cube decl group template id count result)
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owners}
    (observed : ObservedOwned t.cube decl group result owners (f.receivedRows g group) q)
    {l' : ReportLayout} {rows : List (ReportCell report)} {source : Fin dir.entries → ReportBundle}
    {who bank supply privateWidth : ℕ → ℕ} {digits : ℕ → Fin l'.gadgets → Fin l'.countWidth → Bool}
    (same : SameReportCells rows (sourceCells l' (cell ∘ hosts) source u.val who bank supply privateWidth digits))
    (ownerAt : ∀ c : Fin C, who c.val=(owner c.val).val)
    {prog : OpenSuffix.Inputs} {frame current control offsets raw gap origin : ℕ}
    {axis : Fin (t.cube.n+1)} {input written : ℕ → ℕ} {profile placed : Memory w}
    (entry : NativeEntry t.cube frame control axis R input
      (readings (Directory.ISA.publish placed frame raw (dir.directory pp lp))) written)
    {sz np levels keyWidth field portsN : ℕ} {σ : Type} [Fintype σ]
    (aux : N.Site → ℕ) (sites : N.Site ↪ Fin sz) (edges : N.Edge ↪ Fin t.cube.cables) (ports : P ↪ Fin np)
    (F : Fields sz t.cube.cables np C levels keyWidth field σ) {x : σ → Bool} {live : Fin portsN → Fin np}
    (controlEntry : FrozenControlEntry t prog frame current control offsets w
      (fun c => suppliedSize N cell (Fin.cast original.cells.symm c)) written (readings (result.output u)))
    (rep : Represents N cell aux sites edges ports F x) (ids : ∀ c,(F.cells c).val=c.val)
    (room : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^field)
    (hdr : Header frame origin t.cube.cables C dir.entries (readings profile))
    (image : Image F (sites ∘ hosts) live x origin (readings profile))
    (placement : (privateLayout frame origin t.cube.cables C dir.entries dir.description gap).Image
      (readings profile) dir.entries (readings placed))
    (first : frame+112≤raw) (reserve : raw+7*dir.candidates≤origin) (geoEnd : origin+5*t.cube.cables≤t.cube.header.header) :
    ∀ j, (∃ c ∈ rows, (cell (hosts j)).val=c.number) →
      (packets j).delivered report dir.description (OpenSuffix.hostImage frame (readings (result.output u))) ∧
      (packets j).SiteRoom report w dir.description := by
  have equality := original.cells
  subst C
  have begins j : t.cube.cellBank ≤ (packets j).header.siteSlot := by have bound := original.lower j; omega
  have ends j : (packets j).header.siteSlot+dir.description ≤ t.cube.stop := by
    have bound := original.upper j
    have top := Nat.mul_le_mul_right t.cube.cellStride (cell (hosts j)).isLt
    rw [Nat.succ_mul] at top
    change _ ≤ t.cube.cellBank+t.cube.cells*t.cube.cellStride
    omega
  have held := writer.owned_report_deliveries symbols handoff observed u dir.description (cell ∘ hosts) packets
    same ownerAt begins ends original.words
  intro j visited
  refine ⟨?_,original.site j⟩
  exact controlEntry.published_bundle_at entry N cell aux sites edges ports F rep ids room original.supplied hdr image
    placement first reserve geoEnd report (packets j) (cell (hosts j)) (original.lower j) (original.upper j) (held j visited)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalOriginalReportParameters.lean
section

/-! # Original description bytes in the receiver's local report layout -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Crossing Packing CellAddresses DiagonalTallyCellReports RoutingISA

/-- Changing the report scanner's other registers preserves each supplied
description, provided the field width and opaque-body capacity agree. -/
theorem OriginalReportDelivery.atReport {D C w teams : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {t t' : SignedTaskArena.Layout} {dir : Directory.Layout} {N : Network D P bits} {cell : N.Site → Fin C}
    {hosts : Fin dir.entries → N.Site} {owner : ℕ → Fin teams} {issued : Fin teams → Memory w}
    {report target : ReportLayout} {packets : Fin dir.entries → ReportBundle}
    (original : OriginalReportDelivery t dir N cell hosts owner issued report packets)
    (arena : t=t') (width : target.fieldWidth=report.fieldWidth) (capacity : target.bodyCap=report.bodyCap) :
    OriginalReportDelivery t' dir N cell hosts owner issued target packets := by
  subst t'
  refine ⟨original.cells,?_,original.supplied,original.lower,original.upper,?_⟩
  · intro j
    simpa only [ReportBundle.delivered,width,capacity] using original.words j
  · intro j
    obtain ⟨body,description,values,marked,padding,translated⟩ := original.site j
    exact ⟨by simpa only [capacity] using body,by simpa only [width,capacity] using description,
      by simpa only [width] using values,marked,padding,translated⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalLocalReportPreparation.lean
section

/-! # Entering the native report traversal on one original control return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM DiagonalTallyCellReports ReportDirectory DiagonalTallyAllocation
open Evaluator FiniteEvaluator Packing.BottomReports DiagonalResidueRAM TeamContraction TeamContraction.JointHeader
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Padding.Banks

variable (task : Layout) {w team frame offsets ctl live ports bundles b : ℕ}
    (home : Fin bundles → Fin task.cube.cells) (payload : Fin bundles → ReportBundle)
    (digits : ℕ → Fin task.p.report.gadgets → Fin task.p.report.countWidth → Bool)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {regs : Bank w} {mem : Memory w}

local_atom "rep" => reportLayout task.before task.after frame ctl
  task.p.parameters task.p.siteWidth task.p.bodyCap task.cube.stop
local_atom "file" => task.bundleLayout frame ctl bundles
local_atom "rows" => task.controlRows team frame offsets ctl live ports
local_atom "prog" => task.openInputs team frame offsets ctl live ports bundles b home
  (ReportBundle.header ∘ payload)
local_atom "host" => OpenSuffix.hostImage frame (readings mem)
local_atom "cs" => directoryCells file rows rep home payload (grouped file home payload host) digits

/-- The executable report's input follows from its original allocated directory,
the retained private literals and the returned host/group/control publication.
The verification of this state precedes every submitted sparse call. -/
theorem Layout.preparedOriginalReportOnReturn (axis : Fin (task.cube.n+1)) (description : ℕ)
    (r : Returns SignedPrep.controls pub mac regs mem)
    {profile : ℕ → ℕ} {supplied : Fin task.cube.cells → ℕ}
    (control : FrozenControlEntry task prog frame (pub 0).val ctl offsets w supplied profile (readings mem))
    (room : task.OpenRoom frame offsets ctl live ports bundles (2^b) w)
    {reserve axes symbols cap width raw : ℕ} {fields : PositiveFields reserve axes symbols cap task.cube.teams task.dim width}
    (header : HeaderSeed task fields pub raw team mem)
    (owner : Fin task.cube.header.d → ℕ) (demand : ℕ)
    (data : Data task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.K task.cube.s)
    (deck : CubePacket.WordPrepared (gadgetLookup task pub owner team demand data) task.id pub mem)
    (allocated : ReportAllocation task.before task.after (task.cube.cellWriter frame ctl axis) rep cs task.after.reportCursor)
    (literals : ∀ j,(∃ c∈cs,(home j).val=c.number) →
      (payload j).delivered rep description host ∧ (payload j).SiteRoom rep w description)
    (intervals : SiteIntervals cs description task.cube.cellStride)
    (privateFit : ∀ c∈cs,c.privateWires+c.supplied+c.tailWidth<2^w)
    (widthFit : task.p.siteWidth≤w) (sourceFit : task.p.siteWidth+task.p.bodyCap<2^w)
    {u v k : ℕ} (endFit : task.endAddress w u v k<2^w) :
    PreparedReportInput pub r.val.2.2 cs task.after.reportCursor description := by
  have returned := (OpenSuffix.control_return_facts prog control.ready r).2.2.2
  rw [control.frame] at returned
  have inputs := task.signedReportWords control.frame header deck rfl
  have apart := control.frameEnd
  obtain ⟨seed,settings⟩ := task.signedReportSeed home payload control.placement room control.controlWord inputs control.controls
  have ctrlTop := room.controlEnd.trans task.open_table_order.1
  have space : task.after.fresh<2^w ∧ task.dim<2^w := by
    unfold Layout.endAddress Layout.entry gateBase Layout.valuation Layout.tallyBits AfterTasks.localBase at endFit
    omega
  exact preparedInput_owned (description:=description) (pub:=pub) (m:=r.val.2.2) (l:=rep)
    (pre:=task.before) (post:=task.after) (banks:=task.cube.cellWriter frame ctl axis) (q:=task.after.reportCursor)
    file rows home payload host digits (task.signedReportBindings room) control.frame
    seed (room.controls_fit team) settings (by change ctl+28≤task.cube.cellBank; omega)
    (.inr (by change frame+96≤ctl; omega)) literals widthFit space.2 sourceFit space.1
    allocated intervals privateFit returned

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSourcePhysicalReportCursor.lean
section

/-! # The physical starting cursor of a recovered signed report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyCellReports DiagonalTallyAllocation SignedTaskArena
open FiniteEvaluator TeamContraction.JointHeader

variable {w team offsets ctl live ports bundles b reserve axes groups cap width raw : ℕ}
    (sa : SignedTaskArena.Layout) (owner : Fin bundles → Fin sa.cube.cells)
    (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bank : Bank w} {entry : Memory w}
    {l : ReportLayout} {cs : List (ReportCell l)} {cur : ReportCursor} {description : ℕ}
local_atom "frame" => (pub 0).val
local_atom "H" => sa.openInputs team (pub 0).val offsets ctl live ports bundles b owner header

/-- A local builder that prepares a source report on the attained memory
necessarily uses the physical descriptor, packed-operand and reference bases.
The report layout may be related to the selected one by equality of its
frame and control addresses alone. -/
theorem physical_report_cursor (opened : Returns controls pub mac bank entry)
    (seed : PreparedReportInput pub opened.val.2.2 cs cur description)
    {p : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width}
    (copied : HeaderSeed sa p pub raw team entry)
    (ready : OpenSuffix.Ready H frame (readings entry) w)
    (placement : OpenSuffix.Placement H sa.cube sa.before frame (readings entry))
    (start : frame+112 ≤ ctl) (finish : ctl+37 ≤ sa.cube.header.header)
    (controlAt : l.control=ctl) (words : ∀ i : Fin 37, readings entry (ctl+i.val)=sa.controls i.val) :
    cur=sa.after.reportCursor := by
  have image := ((OpenSuffix.run H ready).sound opened.property).2
  have high := sa.open_table_order.1
  have held (x : ℕ) (bound : x<sa.cube.cellBank) (unchanged : x≠frame+90) :
      readings opened.val.2.2 x=readings entry x :=
    (congrFun image x).trans (sa.open_image_low owner header placement x bound unchanged)
  obtain ⟨_,_,_,_,ds,_,_,_,_,_,pk,refs,_⟩ := seed.seeded
  have atFrame : l.frame=frame := seed.framePointer.symm
  rw [atFrame] at ds
  rw [controlAt] at pk refs
  have descriptor : cur.descriptors=sa.after.descriptors :=
    ds.symm.trans ((held _ (by omega) (by omega)).trans copied.seed.words.1)
  have packed : cur.packed=sa.after.packed :=
    pk.symm.trans ((held _ (by omega) (by omega)).trans (words 25))
  have references : cur.refs=sa.after.refs :=
    refs.symm.trans ((held _ (by omega) (by omega)).trans (words 26))
  have zero := seed.first
  cases cur
  simp_all only [AfterTasks.reportCursor]

/-- On the recovered execution the report tape is the exact chosen source
tape, with the startup cursor used by the final operand ledger. -/
theorem ReportArgumentCut.physical_tape (opened : Returns controls pub mac bank entry)
    (report : Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    {src : ReportAssignments cs} (cut : ReportArgumentCut report src cur description)
    {p : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width}
    (copied : HeaderSeed sa p pub raw team entry)
    (ready : OpenSuffix.Ready H frame (readings entry) w)
    (placement : OpenSuffix.Placement H sa.cube sa.before frame (readings entry))
    (start : frame+112 ≤ ctl) (finish : ctl+37 ≤ sa.cube.header.header)
    (controlAt : l.control=ctl) (words : ∀ i : Fin 37, readings entry (ctl+i.val)=sa.controls i.val) :
    ∃ seed : PreparedReportInput pub opened.val.2.2 cs sa.after.reportCursor description,
      (reportAssignmentEquiv cs).symm src=(reportReturnEquiv seed mac opened.val.2.1).symm report := by
  obtain rfl := physical_report_cursor sa owner header opened cut.seed copied ready placement start finish controlAt words
  exact ⟨cut.seed,cut.chosen⟩

/-- Both programs on the attained cut use the cursor of the selected post arena. -/
theorem ReportArgumentCut.atPhysicalCursor (opened : Returns controls pub mac bank entry)
    (report : Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    {src : ReportAssignments cs} (cut : ReportArgumentCut report src cur description)
    {p : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width}
    (copied : HeaderSeed sa p pub raw team entry)
    (ready : OpenSuffix.Ready H frame (readings entry) w)
    (placement : OpenSuffix.Placement H sa.cube sa.before frame (readings entry))
    (start : frame+112 ≤ ctl) (finish : ctl+37 ≤ sa.cube.header.header)
    (controlAt : l.control=ctl) (words : ∀ i : Fin 37, readings entry (ctl+i.val)=sa.controls i.val) :
    Nonempty (ReportArgumentCut report src sa.after.reportCursor description) := by
  obtain ⟨seed,chosen⟩ := cut.physical_tape sa owner header opened report copied ready placement start finish controlAt words
  exact ⟨⟨seed,chosen,cut.argument⟩⟩

/-- Recover both the selected allocator's cursor and its fragment header
from the boot words of the original physical writer. The physical scanner
identifies even the control pointer of the source layout on this execution. -/
theorem ReportArgumentCut.allocator_and_fragment (opened : Returns controls pub mac bank entry)
    (report : Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    {src : ReportAssignments cs} (cut : ReportArgumentCut report src cur description)
    {p : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width} (copied : HeaderSeed sa p pub raw team entry)
    {initial written : ℕ → ℕ} (keep : CubeAllocation.HostRetention sa.cube frame initial written (readings entry))
    (ready : OpenSuffix.Ready H frame (readings entry) w) (placement : OpenSuffix.Placement H sa.cube sa.before frame (readings entry))
    (start : frame+112 ≤ ctl) (finish : ctl+37 ≤ sa.cube.header.header)
    (fields : sa.OpenFields team frame offsets ctl live ports bundles initial) (words : ∀ i : Fin 37, initial (ctl+i.val)=sa.controls i.val)
    (entries : initial (frame+9) ≤ sa.cube.maxRows) (cells : initial (frame+11)=sa.cube.cells)
    {bl : CellBanks.Layout} (alloc : ReportAllocation sa.before sa.after bl l cs sa.after.reportCursor)
    (bankStart : bl.bankStart=sa.cube.cellBank) :
    ∃ realCut : ReportArgumentCut report src sa.after.reportCursor description, realCut.argument=cut.argument ∧
      let data := readings report.val.2.2
      (FragmentRows.Layout.fromFrame frame data).Fits w data ∧ data (frame+92)=ctl ∧
        (∀ j : Fin 37, data (ctl+j.val)=sa.controls j.val) ∧ (FragmentRows.Layout.fromFrame frame data).host.count=sa.cube.cables ∧
          data (frame+9) ≤ sa.cube.maxRows ∧ data (frame+11)=sa.cube.cells := by
  have bound := keep.primary
  have access := ((OpenSuffix.run H ready).sound opened.property).2
  have low := sa.open_table_order.1
  have before : frame+92 < sa.cube.header.header := by omega
  have control : l.control=ctl := by
    have atFrame := cut.seed.framePointer
    have rd := cut.seed.seeded.1
    rw [←atFrame] at rd
    exact rd.symm.trans ((congrFun access _).trans ((sa.open_image_low owner header placement _ (before.trans_le low)
      (by omega)).trans ((keep.lower _ before (by omega) (by omega)).trans fields.controlWord)))
  have loaded (i : Fin 37) : readings entry (ctl+i.val)=sa.controls i.val := by
    have := i.isLt
    exact (keep.geometry start (ctl+i.val) (by omega) (by omega)).trans (words i)
  obtain rfl := physical_report_cursor sa owner header opened cut.seed copied ready placement start finish control loaded
  exact ⟨cut,rfl,cut.header_from_profile sa owner header opened report keep ready placement alloc bankStart start finish fields words entries cells⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end
