-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.DiagonalSignedReceivedSupplyRoom
import OAI.Computability.BorderVNP.DiagonalScheduledEmissionOwners
import OAI.Computability.BorderVNP.DiagonalSignedControlWordRoom
import OAI.Computability.BorderVNP.CubeScatterReturnedPadding
import OAI.Computability.BorderVNP.CubeScatterReturnedOwnedViews
import OAI.Computability.BorderVNP.RoutingISASignedPrepReportDirectory
import OAI.Computability.BorderVNP.PackedNativeDemandCableCast
import OAI.Computability.BorderVNP.DiagonalRegisteredOwnerCoordinates
import OAI.Computability.BorderVNP.DiagonalIssuedJointCharge
import OAI.Computability.BorderVNP.DiagonalCandidateOpenedMemory
import OAI.Computability.BorderVNP.DiagonalIssuedChargeDomains
import OAI.Computability.BorderVNP.DiagonalSourcePhysicalReportCursor
import OAI.Computability.BorderVNP.DiagonalCalendarSourceViewOnInputs
import OAI.Computability.BorderVNP.DiagonalCanonicalCandidateReplay
import OAI.Computability.BorderVNP.DiagonalPinnedIssuedReportFrame
import OAI.Computability.BorderVNP.DiagonalReturnedPreparedOriginalRows
import OAI.Computability.BorderVNP.DiagonalSignedSharedCandidate
import OAI.Computability.BorderVNP.DiagonalSignedDictionaryRoom

set_option Elab.async true

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalJointReceivedArguments.lean
section

/-! # Reading the argument scanner directly from the returned joint route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock RoutingISA.Transmission
open RoutingISA.CompactMachine CellMacro.Generator BorderVNP.Cube BorderVNP.Cube.Physical Routing
open scoped Classical

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {receive : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext wire D pp lp receive origin stride H pins}
    {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    {group : Fin ar.header.d → Fin (R+1)} {template : DiagonalTallyPacketEmit.Frame} {count : ℕ}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    (U : Fin (R+1) → PinStart SparseExterior.driver n w) (a : PinStart.JointPrefix id U)
    (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count (PinStart.ownedVisits (ar:=ar) U a))

include writer symbols handoff

set_option maxHeartbeats 1200000 in
/-- The scanner's words and its complete pair payloads come from the real
common and local route rows, after the actual constant installation on this
tuple. The full bits of each received tape are available before the owned or
report scans impose further checks. -/
theorem SharedWriters.received_on_joint_prefix (u : Fin (R+1)) :
    let V := PinStart.visits id U (a u)
    let frame := readings (U u).pub 0
    let owner := fun x => (group x).val
    ar.ReplayRoom w frame ∧ ar.ScannerWords frame u.val decl.1.val owner
      (readings (U u).pub) (readings V.constants.val.2.2) decl.2 ∧
      LocalReceived ar frame u.val decl owner V.constants.val.2.2 := by
  intro V frame owner
  obtain ⟨_,run⟩ := handoff.install u
  obtain ⟨words,views⟩ := writer.replayInputs_after_install ar decl group symbols u template id count
    handoff.banks handoff.spacing (handoff.room u) (handoff.table u) (handoff.frame u) (handoff.source u)
    (handoff.fits u) (handoff.fields u) run
  have pub : (U u).pub=(H u).pub := handoff.pub u
  have room : ar.ReplayRoom w frame := by rw [show frame=readings (H u).pub 0 from congrFun (congrArg readings pub) 0]; exact handoff.room u
  rw [←pub] at words views
  refine ⟨room,words,?_⟩
  intro p high localOwner
  exact ⟨f.receivedRows g group p,(writer.declaredRows symbols p).2.2.1,views p high localOwner⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalJointOwnedCableClock.lean
section

/-! # The occupied cable and padding rows on a jointly supported preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator Evaluator CellMacro.Generator Crossing NativeIntervals HostAddress

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {receive : ℕ → Fin (R+1)} {origin stride : ℕ}
    {hist : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext wire D pp lp receive origin stride hist pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    {a : SignedTaskArena.Layout} {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    (U : Fin (R+1) → PinStart SparseExterior.driver n w) (p : PinStart.JointPrefix id U)
    {decl : LengthDeclaration a.cube.n a.cube.header.d} {group : Fin a.cube.header.d → Fin (R+1)}
    {A : Type*} [Fintype A] (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d)
    (recv : A → Fin a.cube.cells) (width : A → ℕ)
    {template : DiagonalTallyPacketEmit.Frame} {count ctl : ℕ}

set_option quotPrecheck false
local_atom "owners" => greedyOwner R a.cube.b a.cube.s label recv width
local_atom "F" => PinStart.ownedVisits (ar:=a.cube) U p
local notation3 (prettyPrint := false) "V(" u ")" => PinStart.visits id U (p u)

set_option maxHeartbeats 1600000 in
/-- The occupied cable scans at the actual owned return see precisely the
owner chosen by the native assignment and the interval loads of the original
network. Team number, directory pointer and cable count come from the
protected primary header. -/
theorem SharedWriters.cables_on_joint_prefix (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) a.cube.header.blocks a.cube.K a.cube.h decl group)
    (handoff : OwnedHandoff f g src a.cube decl group template id count F)
    {q : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) owners}
    (receipt : ObservedOwned a.cube decl group F owners (f.receivedRows g group) q) (u : Fin (R+1))
    {bits : ℕ} {rr rt : Bank w} {initial last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory a.cube.n bits (hist u).pub (hist u).macros rr initial es rt last)
    (data : DataReady (hist u).pub W.dataInput)
    (records : (DataWriter.layout (readings (hist u).pub) (readings W.dataInput)).output=a.cube.records)
    (source : src u=readings W.sharedInput) (profile : ℕ → ℕ) :
    let head := readings (U u).pub 0
    let mem := readings (V(u)).owned.val.2.2
    let host := HostScatter.Layout.fromFrame head mem
    NativeEntry a.cube head ctl decl.1 R profile (readings initial) (readings W.dataInput) →
    GroupWeights.PhysicalImage (LocalRow.weightLayout a.cube head decl.1.val) profile
      a.cube.header.blocks a.cube.b a.cube.K a.cube.h decl label recv width →
    readings initial head=u.val → readings initial (head+7)=a.cube.cables → readings initial (head+72)=a.cube.hostDirectory →
    ∀ {dim m : ℕ} {P : Type} {bs : P → ℕ} (N : Network dim P bs) (cell : N.Site → Fin a.cube.cells)
        (il : NativeIntervals.Layout) (before interval : ℕ → ℕ) (ord : N.CrossingEdge cell ≃ Fin m)
        (row : Fin m ↪o Fin il.count) (code : Label (a.cube.n+1) a.cube.header.d ↪ Fin il.alphabet),
      PhysicalRows N cell il before ord row Fin.valEmbedding label code →
      HostScatter.ResidentRows host il before interval mem a.cube.n a.cube.header.d a.cube.header.blocks a.cube.b a.cube.h a.cube.K a.cube.s →
      (∀ pair, load (cablePair ord (crossSrc N cell) (crossDst N cell) label) (crossWidth N cell ∘ ord.symm) pair ≤ a.cube.header.blocks*(a.cube.h*a.cube.b)) →
      ∃ _ : host.ScheduledCables mem (a.cube.header.blocks*(a.cube.h*a.cube.b)) decl.1 (fun z => (group z).val),
        host.team=u.val ∧ host.count=a.cube.cables := by
  intro head mem host entry image team countWord cellPointer dim m P bs N cell il before interval ord row code rows resident cap
  have pubEq : (U u).pub=(hist u).pub := handoff.pub u
  have frame : head=readings (hist u).pub 0 := congrFun (congrArg readings pubEq) 0
  have keep := writer.owned_host_retention symbols handoff receipt u W data records source profile (frame ▸ entry)
  have saved (i : ℕ) (hi : i ∈ ([0,1,7,15,65,66,67,72,87,92] : List ℕ)) :
      mem (head+i)=readings initial (head+i) := by
    exact keep.open_frame _ hi
  have hosted : host.cells=a.cube.hostDirectory := (saved 72 (by decide)).trans cellPointer
  have stored := writer.bare_received_owner U p label recv width symbols handoff receipt u W data records source profile entry image
  have axis : chosen a.cube.b a.cube.s q.1=decl.1 := congrArg Prod.fst receipt.observed.1
  have cellOwner (c : Fin a.cube.cells) : mem (host.cells+2*c.val)=(group (label c decl.1)).val := by
    rw [hosted]
    exact (stored c).trans (by rw [axis,receipt.allocation])
  exact ⟨resident.scheduledCables rows (handoff.room u).alphabet decl.1 (fun z => (group z).val) cellOwner cap,
    (saved 0 (by decide)).trans team,(saved 7 (by decide)).trans countWord⟩

/-- One interval publication supplies both padding and cable rows: the
occupied widths used by the guard and the receiving endpoint words used by
the argument loop come from the same real writer and owned return. -/
theorem SharedWriters.owned_argument_rows (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) a.cube.header.blocks a.cube.K a.cube.h decl group)
    (handoff : OwnedHandoff f g src a.cube decl group template id count F)
    {q : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) owners}
    (receipt : ObservedOwned a.cube decl group F owners (f.receivedRows g group) q) (u : Fin (R+1))
    {bits broadcast : ℕ} {rr rt : Bank w} {initial last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory a.cube.n bits (hist u).pub (hist u).macros rr initial es rt last)
    (ready : DataReady (hist u).pub W.dataInput)
    (records : (DataWriter.layout (readings (hist u).pub) (readings W.dataInput)).output=a.cube.records)
    (source : src u=readings W.sharedInput)
    {dim m : ℕ} {P : Type} {bs : P → ℕ} (N : Network dim P bs) (cell : N.Site → Fin a.cube.cells)
    (il : NativeIntervals.Layout) (previous dir : ℕ → ℕ) {ord : N.CrossingEdge cell ≃ Fin m}
    {row : Fin m ↪o Fin il.count} (hz : a.cube.header.d^(a.cube.n+1)=il.alphabet)
    (rows : PhysicalRows N cell il previous ord row Fin.valEmbedding label (productCode a.cube.n a.cube.header.d il.alphabet hz))
    (interval : il.Image previous il.count dir) (fit : il.Fits w previous) (fields : il.Fields previous)
    (atFrame : il.frame=readings (hist u).pub 0) (space : HostScatter.CableColumns a.cube il.frame il previous)
    (widths : il.widths=a.cube.widthBase) (low : ∀ z<a.cube.publicBase, dir z=readings initial z)
    (fixed : CubeAllocation.HostPointers a.cube il.frame (readings initial))
    (team : readings initial il.frame=u.val) (cells : readings initial (il.frame+7)=a.cube.cables)
    (cap : ∀ pair, load (cablePair ord (crossSrc N cell) (crossDst N cell) label) (crossWidth N cell ∘ ord.symm) pair ≤ a.cube.header.blocks*(a.cube.h*a.cube.b))
    (entry : NativeEntry a.cube il.frame ctl decl.1 R (LocalRow.powerHeaderImage a.cube broadcast dir) (readings initial) (readings W.dataInput))
    (image : GroupWeights.PhysicalImage (LocalRow.weightLayout a.cube il.frame decl.1.val) (LocalRow.powerHeaderImage a.cube broadcast dir)
      a.cube.header.blocks a.cube.b a.cube.K a.cube.h decl label recv width) :
    let head := readings (U u).pub 0
    let mem := readings (V(u)).owned.val.2.2
    let host := HostScatter.Layout.fromFrame head mem
    Padding.Returned a.cube decl.1 group u head w mem (fun k => dir (il.widths+k)) ∧
      ∃ _ : host.ScheduledCables mem (a.cube.header.blocks*(a.cube.h*a.cube.b)) decl.1 (fun z => (group z).val),
        host.team=u.val ∧ host.count=a.cube.cables := by
  intro head mem host
  have base : head=il.frame := (congrFun (congrArg readings (handoff.pub u)) 0).trans atFrame.symm
  have pad := writer.returned_padding N cell il previous dir rows interval cap symbols handoff receipt u W ready records
    source fit fields atFrame space widths low entry fixed
  have resident := writer.owned_host_columns symbols handoff receipt u W ready records source il previous dir interval
    fit fields atFrame space widths low entry (fixed 91 (by decide) _ rfl) (fixed 93 (by decide) _ rfl) (fixed 94 (by decide) _ rfl)
  have ptr := fixed 72 (by decide) a.cube.hostDirectory rfl
  rw [←base] at entry image team cells ptr
  refine ⟨pad,?_⟩
  exact writer.cables_on_joint_prefix U p label recv width symbols handoff receipt u W ready records source _
    entry image team cells ptr
    N cell il previous dir ord row _ rows resident cap

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalJointArgumentAssembly.lean
section

/-! # The complete argument charge on one actual supported team and pin -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM RoutingISA RoutingISA.Transmission RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows BorderVNP.Cube.TeamRowSources
open Scatter.Assignment FiniteEvaluator FiniteEvaluator.OpenSuffix Evaluator CellMacro.Generator CellDispatch DiagonalTallyCellReports
open scoped Classical

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {receive : ℕ → Fin (R+1)} {origin stride : ℕ}
    {hist : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext wire D pp lp receive origin stride hist pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    {a : SignedTaskArena.Layout} {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    (U : Fin (R+1) → PinStart SparseExterior.driver n w) (p : PinStart.JointPrefix id U)
    {decl : LengthDeclaration a.cube.n a.cube.header.d} {group : Fin a.cube.header.d → Fin (R+1)}
    {Site E I A P : Type} [Fintype A] [Fintype P]
    {label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d} {recv : A → Fin a.cube.cells} {incoming : A → ℕ}
    {template : DiagonalTallyPacketEmit.Frame} {count : ℕ}
    {X width publicDepth chunkDepth originalTeams parameters exponent description fixedTicks : ℕ}
    {profile assigned : ℕ → ℕ}
    {offsets ctl live ports bundles b : ℕ} {bundleOwner : Fin bundles → Fin a.cube.cells}
    {bundleHeader : Fin bundles → Packing.BottomReports.BundleHeader}

set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
local_atom "owners" => greedyOwner R a.cube.b a.cube.s label recv incoming
local_atom "family" => PinStart.ownedVisits (ar:=a.cube) U p

variable (u : Fin (R+1))
local_atom "pub" => (U u).pub
local_atom "head" => (pub 0).val
local_atom "V" => PinStart.visits id U (p u)
local_atom "mac" => CompactMachine.install SparseExterior.driver n (U u).routines
local_atom "ownedMem" => (V).owned.val.2.2
local_atom "argMem" => (V).reports.val.2.2
local_atom "parts" => (argumentVisitsEquiv pub mac (V).reports.val.2.1 argMem).symm (V).arguments
local_atom "host" => HostScatter.Layout.fromFrame head (readings ownedMem)
local_atom "ws" => LocalRow.weightLayout a.cube head decl.1.val
local_atom "ts" => LocalRow.teamLayout a.cube R
local_atom "H" => a.openInputs u.val head offsets ctl live ports bundles b bundleOwner bundleHeader

/-- A returning argument phase reads the original route's literal pair words,
the owned interval rows, and the same sparse tasks and report directory as
its local continuation. The cost uses the two true source packet depths and
the complete original-power rectangle. -/
theorem SharedWriters.arguments_on_joint_prefix (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) a.cube.header.blocks a.cube.K a.cube.h decl group)
    (handoff : OwnedHandoff f g src a.cube decl group template id count family)
    {q : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) owners}
    (observed : ObservedOwned a.cube decl group family owners (f.receivedRows g group) q)
    (schedule : GroupWeights.ScheduleResult ws ts profile assigned)
    (image : GroupWeights.PhysicalImage ws profile a.cube.header.blocks a.cube.b a.cube.K a.cube.h decl label recv incoming)
    (pass : (TeamBudget.Layout.mk (R+1) X a.cube.teamTotals).Passes assigned)
    (copies : 1≤a.cube.K) (hw : 0<w) (descPositive : 1≤description)
    (fixedCost : (CubeConstants.install id).slots ≤ fixedTicks)
    (used : ℕ → ℕ) (padding : Padding.Returned a.cube decl.1 group u head w (readings ownedMem) used)
    (occupied : ∃ _ : (host).ScheduledCables (readings ownedMem) (a.cube.header.blocks*(a.cube.h*a.cube.b))
        decl.1 (fun z => (group z).val), (host).team=u.val ∧ (host).count=a.cube.cables)
    (ready : Ready H head (readings ownedMem) w) (fr : FragmentDirectoryInput pub argMem)
    (desc : LabelIndex.Layout) (after : ℕ → ℕ) (z axes : ℕ)
    (cableCount : desc.cableCount=a.cube.cables) (frCables : fr.layout.host.count=a.cube.cables)
    (frRows : fr.layout.count≤desc.deliveryCount) (frCells : fr.layout.cells≤desc.cells)
    (native : PinStart.SparseSource id U (p u)) {places : ℕ → CellPacket.Placed Site} {geom : ℕ → ℕ} {extra : ℕ → List CellSparse.Record}
    (production : ProducedRoster a (H).control (readings (parts).1.val.2.2) places geom extra native.source)
    (S : SparseReportSources Site E I P a.cube decl label recv incoming assigned u.val description publicDepth chunkDepth
      originalTeams parameters exponent native.source fr.layout (readings argMem) (H).control (readings (parts).1.val.2.2))
    (cursor : ReportCursor) (seed : PreparedReportInput pub (V).controls.val.2.2 S.reportRows cursor description) :
    let input := PinStart.afterRoute id U (p u)
    traceCost input.val.1+privateDirectoryTicks pub input.val.2.2 ≤
      fixedTicks+
      argumentDirectory a.cube.cells bundles+32*descriptorTicks desc after z axes ws ts+
      (82*desc.cableCount+cubeCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s width*(a.cube.alphabet^2+X+1))+
      cellWork w (2^publicDepth+2^chunkDepth) (originalTeams*(parameters*exponent)) X := by
  intro input
  obtain ⟨room,words,received⟩ := writer.received_on_joint_prefix U p symbols handoff u
  have legal : passesLengths a.cube.b a.cube.s q.1 decl := (passesLengths_iff ..).mpr observed.observed.1.symm
  have numbering : (fun z : Fin a.cube.header.d => assigned (a.cube.ownerBase+z.val))=fun z => (group z).val := by
    funext z
    exact (greedyOwner_stored schedule q.1 legal label recv incoming image z).trans (congrArg (fun h => (h z).val) observed.allocation)
  have tail := padding.tail
  have numeric : Padding.TailHeader decl.1 (fun z => (group z).val) (Function.Embedding.refl ℕ) u.val
      (Padding.Layout.fromFrame head (readings ownedMem)) (readings ownedMem) used a.cube.header.blocks a.cube.b a.cube.h a.cube.K a.cube.s :=
    ⟨tail.alphabet,tail.banks,tail.site,tail.owners,tail.widths,tail.triples⟩
  obtain ⟨cables,team,physicalCount⟩ := occupied
  rw [←numbering] at words received numeric cables
  have positive : 0<a.cube.h*a.cube.b := Nat.pos_of_mul_pos_left room.payload
  have cost := PinStart.arguments_source_clock (width:=width) id U u (p u) native a copies room schedule image positive room.alphabet pass hw descPositive
    desc after z axes words received used numeric team cables (physicalCount.trans cableCount.symm).le H ready le_rfl
    fr (frCables.trans cableCount.symm).le frRows frCells production S cursor seed
  rw [show (H).bundles.bundles=bundles from rfl] at cost
  exact cost.trans (by gcongr)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FragmentTaskRetainedRanks.lean
section

/-! # Task marker ranks on the native geometry and control returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open CellPacketGeometry CellPacketGeometry.LiveWords ParseBatchSort VPVNP.VerifierNetwork
open Packing Packing.CellAddressCircuit GeometryFrameEncoding
open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM RoutingISA.SignedTaskArena

variable {X Y V Z H E I Orig Pins : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype Z] [Fintype H]
    [Fintype E] [Fintype I] [Fintype Pins]
variable {s m n C d k w J P W active reserve v sites cells q : ℕ}
    (F : Fields s m n C d k w (Z ⊕ Bool)) (hk : k ≤ w) (old : Fin J → Fin s) (ports : Fin P → Fin n)
    (controls : Fin v → Fin (2^w)) (sewn : Frame ((X ⊕ Fin reserve) ⊕ V) (Z ⊕ Bool))
    (keep : Frame ((X ⊕ Fin reserve) ⊕ V) H) (hist : Frame (X ⊕ Y) (V ⊕ Unit))
    (ord : Y ≃ Fin active) (fit : active ≤ reserve) (x : X → Bool) (word : Fin reserve → Bool)
variable (T : Template E I Orig sites cells) (up : Frame Pins (Base sites k w E I))
    (anchors : Frame Pins (Fin sites × Fin q)) (baseOwner : Fin sites → Fin cells) (pin : Orig → T.Fields)
    (pad : sites < 2^q) (feed : Frame ((Z ⊕ Bool) ⊕ H) Pins) (hdr preceding bundleBits : ℕ)
variable {pub : Arg → Word W} {mac : TeamOpcode.Macros W 8} {reg after : RoutingISA.Bank W} {mem result : Memory W}
    {fresh dest clock : ℕ} {es : List (TeamRAM.Event W)}
local notation3 "wordBase" => packetBase dest m C J P v
local notation3 "packet" => (T.orderedFrame up anchors baseOwner pin pad wordBase hdr).subst feed

/-- The actual native return of the joined terminal emitter supplies the
numeric task bounds at the published descriptor inverse addresses. The
word-sorted and descriptor-sorted banks occupy different ranges in that
one physical output. -/
theorem packet_return_taskRanks (width : w≤W) (wide : 2^T.chunkDepth ≤ 2^w)
    (run : GeometryReturn pub mac reg mem fresh dest clock
      (emittedWords hist ord fit (emitter F hk old ports (privateControls F old controls packet) sewn keep) x word)
      es after result) :
    (GeometryDirectories.published wordBase T.publicDepth T.chunkDepth cells T.chunkLabels.length
      (RoutingOutputs.controlsBase dest m C J P) preceding bundleBits).MarkerBounds cells (readings result) := by
  let input := branch hist ord fit x word
  let words := (packet_return hk old ports keep hist ord fit x word F controls packet sewn width run).2
  apply T.publishedTaskRanks up anchors baseOwner pin pad wordBase hdr _ preceding bundleBits
    (feed.eval (Sum.elim (sewn.eval input) (keep.eval input))) wide
  intro i
  exact (words i).trans (congrArg value (funext fun j => Frame.subst_eval ..))

/-- The saved index and advice words end before both the 37-word controller
and the actual inverse descriptor bank written by this terminal emitter. -/
theorem packet_reader_floor (floor fresh profile gates words digit m C J P controls p d cells chunks preceding bundleBits : ℕ)
    (before : floor ≤ fresh) :
    let origin := GeometryAdvice.Allocation.dest fresh profile gates words digit
    let ctl := RoutingOutputs.controlsBase origin m C J P
    let dir := GeometryDirectories.published (packetBase origin m C J P controls) p d cells chunks ctl preceding bundleBits
    floor ≤ ctl ∧ floor ≤ dir.sorted := by
  intro origin ctl dir
  have freshOutput : fresh ≤ origin := by dsimp only [origin,GeometryAdvice.Allocation.dest,GeometryAdvice.Allocation.temp]; omega
  have controlsAfter : origin ≤ ctl := by dsimp only [ctl,RoutingOutputs.controlsBase,RoutingOutputs.bases]; omega
  have low := before.trans (freshOutput.trans controlsAfter)
  exact ⟨low, (low.trans (Nat.le_add_right ctl controls)).trans (Nat.le_add_right _ (2^p+2^p))⟩

/-- The native output count places the entire descriptor inverse array after
the controller and before the cube header at the end of reconstruction. -/
theorem packet_descriptor_room {fresh profile gates words digit W m C J P controls p d : ℕ}
    (head geomCells chunks preceding bundleBits : ℕ) (frame : head+112 ≤ fresh) (fixed : 37 ≤ controls)
    (emitted : m*3+(RoutingOutputs.count m C J P+((C+(J+C))+(controls+Total p d))) ≤ words) :
    let origin := GeometryAdvice.Allocation.dest fresh profile gates words digit
    let ctl := RoutingOutputs.controlsBase origin m C J P
    let dir := GeometryDirectories.published (packetBase origin m C J P controls) p d geomCells chunks ctl preceding bundleBits
    head+112 ≤ dir.sorted ∧ ctl+37 ≤ dir.sorted ∧ dir.sorted+2*dir.padded ≤ GeometryAdvice.Allocation.stop fresh profile gates words digit W := by
  intro origin ctl dir
  have first : fresh ≤ origin := by dsimp only [origin,GeometryAdvice.Allocation.dest,GeometryAdvice.Allocation.temp]; omega
  have originCtl : origin ≤ ctl := by
    dsimp only [ctl,RoutingOutputs.controlsBase,RoutingOutputs.bases]
    omega
  have afterCtl : ctl+37 ≤ dir.sorted := by
    change ctl+37 ≤ ctl+controls+(2^p+2^p)
    exact (Nat.add_le_add_left fixed ctl).trans (Nat.le_add_right ..)
  refine ⟨frame.trans (first.trans (originCtl.trans ((Nat.le_add_right ..).trans afterCtl))),afterCtl,?_⟩
  have finish : dir.sorted+2*dir.padded = origin+
      (m*3+(RoutingOutputs.count m C J P+((C+(J+C))+(controls+Total p d)))) := by
    dsimp only [dir,GeometryDirectories.published,packetBase,descriptorBank,ctl,RoutingOutputs.controlsBase,
      RoutingOutputs.bases,RoutingOutputs.count,Total]
    ring
  rw [finish]
  apply (Nat.add_le_add_left emitted origin).trans
  change origin+words ≤ origin+words+_+_
  exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)

end PackedHistoryCircuit.Retained

namespace RoutingISA.SignedTaskArena

open FiniteEvaluator VPVNP.BurstRAM Packing

/-- The actual private-slot writes and the compacted seven-word demand rows
preserve the inverse bank, which follows all original and live pair slots. -/
theorem GeometryDirectories.MarkerBounds.after_directory {g : GeometryDirectories} {cells width frame origin edges C next gap : ℕ}
    (D : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) {profile placed : Memory width}
    (ranks : g.MarkerBounds cells (readings profile))
    (slots : (RoutingOutputs.privateLayout frame origin edges C D.entries D.description gap).Image
      (readings profile) D.entries (readings placed))
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin)
    (before : RoutingOutputs.controlsBase origin edges C D.entries (D.teams*D.sites) ≤ g.sorted) :
    g.MarkerBounds cells (readings (Directory.ISA.publish placed frame next (D.directory pp lp))) := by
  let ctl := RoutingOutputs.controlsBase origin edges C D.entries (D.teams*D.sites)
  change ctl ≤ g.sorted at before
  have used := Nat.mul_le_mul_left 7 (D.directory_length_le pp lp)
  apply ranks.retained le_rfl
  intro a lower _
  have addr : a = ctl+(a-ctl) := by omega
  rw [addr]
  exact congrArg Fin.val (PackedHistoryCircuit.directoryPublished_control (live := D.teams*D.sites)
    (D.directory pp lp) slots low (by omega) (a-ctl))

variable {g : GeometryDirectories} {cells count w : ℕ} (t : Layout)
    {team frame offsets ctl live ports bundles b : ℕ} (owner : Fin bundles → Fin t.cube.cells)
    (header : Fin bundles → BottomReports.BundleHeader)
local notation3 "opening" => t.openInputs team frame offsets ctl live ports bundles b owner header

/-- Ownership, host scatter, the compact bundle writer and the actual cell
control writer preserve the earlier inverse descriptor rank columns. -/
theorem Layout.open_return_markerBounds {initial written : ℕ → ℕ} {input output : Memory w}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {regs endRegs : Bank w} {es : List (TeamRAM.Event w)}
    (base : (pub 0).val=frame)
    (retention : CubeAllocation.HostRetention t.cube frame initial written (readings input))
    (place : OpenSuffix.Placement opening t.cube t.before frame (readings input))
    (ready : OpenSuffix.Ready opening frame (readings input) w)
    (run : Runs pub mac OpenSuffix.code regs input es endRegs output)
    (ranks : g.MarkerBounds cells initial) (size : count ≤ cells)
    (lo : frame+112 ≤ g.sorted+g.padded) (hi : g.sorted+2*g.padded ≤ t.cube.header.header) :
    g.MarkerBounds count (readings output) := by
  have real : OpenSuffix.Ready opening (pub 0).val (readings input) w := base ▸ ready
  have image := ((OpenSuffix.run opening real).sound run).2
  change readings output= (opening).image (pub 0).val (readings input) at image
  have upper := t.open_table_order.1
  apply ranks.retained size
  intro a low high
  rw [image,base,t.open_image_low owner header place a (by omega) (by omega)]
  exact retention.lower a (high.trans_le hi) (by omega) (by omega)

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCandidateReportedMarkers.lean
section

/-! # Original descriptor ranks through an actual signed report return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.GroupWeights Cube.LabelIndex Cube.Tally
open CubeHeaderInstall CubeArena TeamContraction TeamContraction.JointHeader LocalRow Transmission
open VPVNP.BurstRAM
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open scoped Classical

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {D₀ : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {mem : Memory w}
    {initialBase receivingBase : ℕ} {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {I : Type*} [Fintype I] {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {representative : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
local_atom "dec" => Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
  (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j))
variable (site : CandidateSite (X:=X) t.cube D₀ pp lp raw representative
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receivingBase pins fields f guess pub mac reg mem resides keyID sizes N cell recv size)
    {origin : ℕ}
local_atom "frame" => (pub 0).val
local_atom "table" => bases origin t.cube.cables t.cube.cells D₀.entries
local_atom "ctl" => controlsBase origin t.cube.cables t.cube.cells D₀.entries (D₀.teams*D₀.sites)
variable (team : Fin (R+1)) (host : Fin D₀.entries → Fin t.cube.cells) (source : Fin D₀.entries → ReportBundle)
    {b gap : ℕ} {ownedPub : Arg → Word w} {ownedMac : TeamOpcode.Macros w 8} {ownedReg : Bank w} {out : Memory w}
local_atom "prog" => t.openInputs team.val frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites)
  D₀.entries b host (ReportBundle.header ∘ source)
local_atom "pre" => t.controlRows team.val frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites)
local_atom "groups" => t.bundleLayout frame ctl D₀.entries

omit [Fintype P] [Fintype A] in
/-- Both markers of every descriptor are in the protected original packet
range; the very control return of this candidate retains their values. -/
theorem CandidateSite.opened_marker_bounds
    {supplied : Fin t.cube.cells → ℕ}
    (control : FrozenControlEntry t prog frame (ownedPub 0).val ctl (Bases.ends table) w supplied
      (readings site.receipt.history.dataInput) (readings out))
    (place : (privateLayout frame origin t.cube.cables t.cube.cells D₀.entries D₀.description gap).Image
      (readings site.geometry) D₀.entries (readings site.middle))
    (lo : frame+112≤receivingBase) (storage : receivingBase+7*D₀.candidates≤origin)
    (advance : Returns SignedPrep.controls ownedPub ownedMac ownedReg out)
    (dirs : SignedTaskArena.GeometryDirectories) {C : ℕ} (ranks : dirs.MarkerBounds C (readings site.geometry))
    (lower : ctl+37≤dirs.sorted+dirs.padded) (upper : dirs.sorted+2*dirs.padded≤t.cube.header.header) :
    dirs.MarkerBounds C (readings advance.val.2.2) := by
  have kept := site.opened_original_packet N t cell recv size raw team host source control place lo storage advance
  exact ranks.retained le_rfl (fun j h₁ h₂ => kept.2 j (lower.trans h₁) (h₂.trans_le upper))

section Task

open SignedTaskArena FragmentRows GeometryAdvice
variable {fresh fieldHeader gates outputs bitWidth descriptorColumn : ℕ}
local_atom "tapeStart" => Allocation.dest fresh fieldHeader gates outputs bitWidth
local_atom "report₀" => reportLayout t.before t.after frame ctl t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local_atom "dirs" => SignedTaskArena.GeometryDirectories.mk t.p.sorted t.p.padded t.p.stops t.p.bundlePayload t.p.bundleInverse
variable (counts : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)
local_atom "cs₀" => directoryCells groups pre report₀ host source
  (grouped groups host source (OpenSuffix.hostImage frame (readings out))) counts

set_option maxRecDepth 7000
set_option maxHeartbeats 2200000

omit [Fintype P] [Fintype A] in
/-- On any actual returned report of this candidate, the descriptor markers
are read from the original attained geometry return and the task extent
is needed precisely at the physical rows owned by this team. -/
theorem CandidateSite.report_task_geometry
    {supplied : Fin t.cube.cells → ℕ}
    (control : FrozenControlEntry t prog frame (ownedPub 0).val ctl (Bases.ends table) w supplied
      (readings site.receipt.history.dataInput) (readings out))
    (place : (privateLayout frame origin t.cube.cables t.cube.cells D₀.entries D₀.description gap).Image
      (readings site.geometry) D₀.entries (readings site.middle))
    (lo : frame+112≤receivingBase) (storage : receivingBase+7*D₀.candidates≤origin)
    (advance : Returns SignedPrep.controls ownedPub ownedMac ownedReg out)
    {banks : CellBanks.Layout} {q : ReportCursor} {description : ℕ}
    (alloc : ReportAllocation t.before t.after banks report₀ cs₀ q) (seed : PreparedReportInput ownedPub advance.val.2.2 cs₀ q description)
    (report : Returns prepareCellReports ownedPub ownedMac advance.val.2.1 advance.val.2.2)
    (dest : origin=tapeStart) (start : frame+112 ≤ fresh) (cap : t.cube.cells≤t.p.report.cells)
    (total : t.cube.cables*3+(Packing.RoutingOutputs.count t.cube.cables t.cube.cells D₀.entries (D₀.teams*D₀.sites)+
      ((t.cube.cells+(D₀.entries+t.cube.cells))+(37+(descriptorColumn+2*t.p.padded)))) ≤ outputs)
    (cube : t.cube.header.header=Allocation.stop fresh fieldHeader gates outputs bitWidth w)
    (sorted : t.p.sorted=ctl+37+descriptorColumn) (ranks : (dirs).MarkerBounds t.cube.cells (readings site.geometry))
    (bank : banks.bankStart=t.cube.cellBank) (stride : banks.stride=t.cube.cellStride) :
    t.SparsePlacement frame ctl ∧ TaskSourceGeometry t frame (Bases.ends table) ctl (readings report.val.2.2) (some team.val) := by
  have next : origin+outputs ≤ t.cube.header.header := by
    rw [dest,cube]; dsimp only [Allocation.stop,Allocation.packed,Allocation.dense]; omega
  have afterControl : ctl+37+descriptorColumn+2*t.p.padded≤origin+outputs := by
    dsimp only [controlsBase,bases,Packing.RoutingOutputs.count] at total ⊢
    omega
  have typed := site.opened_marker_bounds N t cell recv size raw team host source control place lo storage advance dirs
    ranks (by dsimp only; omega) (by dsimp only; omega)
  have setup := t.signedReport_owned_inputs host source counts (by simpa only [control.frame] using control.ready)
    control.frame advance
  obtain ⟨tape,rfl⟩ := (reportReturnEquiv seed ownedMac advance.val.2.1).surjective report
  subst origin
  have trueFrame : readings ownedPub 0=frame := control.frame
  have built := reportReturn_task_geometry_owned alloc seed ownedMac advance.val.2.1 tape (trueFrame.symm ▸ start)
    cap total cube sorted typed trueFrame.symm bank stride setup.1 team.val setup.2
  simpa only [trueFrame] using built

end Task
end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalIssuedCandidateGeometry.lean
section

/-! # The reached control words and typed geometry on an issued report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.GroupWeights Cube.LabelIndex Cube.Tally
open CubeHeaderInstall CubeArena TeamContraction TeamContraction.JointHeader LocalRow Transmission
open VPVNP.BurstRAM
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open scoped Classical

open SignedTaskArena FragmentRows GeometryAdvice

/-- The issued sparse compiler reads the returned report RAM. Its input
contains the same grouped rows and the untouched public marker tables
that the native opening received at this site. -/
structure IssuedGeometry (task : SignedTaskArena.Layout) (team frame offsets ctl live ports word : ℕ)
    (profile source opened reported : ℕ → ℕ) : Prop where
  /-- The grouped rows at the return of the original control scan. -/
  grouped : opened=(task.controlRows team frame offsets ctl live ports).published source
  /-- The packet body, after the fixed 37 control words, retains the profile image. -/
  body : ∀ z, ctl+37≤z → z<task.cube.header.header → opened z=profile z
  /-- The scalar frame of the actual compact task rows. -/
  fields : (task.controlRows team frame offsets ctl live ports).Fields reported
  /-- The native word width at primary word 30. -/
  wordWidth : reported (frame+30)=word
  /-- The first private call directory follows the pre-task allocation. -/
  callLimit : reported (frame+14)=task.before.limit
  /-- The actual location of the emitted task array. -/
  tasks : reported (frame+89)=(task.tasks team frame offsets ctl).tasks
  /-- The indirect pointer to the real task controls. -/
  pointer : reported (frame+92)=ctl
  /-- All scalar controls are the ones installed for this task. -/
  controls : ∀ i : Fin 37, reported (ctl+i.val)=task.controls i.val
  /-- The report address ranges fit the native sparse reservation. -/
  placement : task.SparsePlacement frame ctl
  /-- The marked sections retain their stored counts, inverses, and owner. -/
  geometry : TaskSourceGeometry task frame offsets ctl reported (some team)

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {D₀ : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {mem : Memory w}
    {initialBase receivingBase : ℕ} {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {I : Type*} [Fintype I] {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {representative : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
local_atom "dec" => Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
  (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j))
variable (site : CandidateSite (X:=X) t.cube D₀ pp lp raw representative
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receivingBase pins fields f guess pub mac reg mem resides keyID sizes N cell recv size)
    {origin : ℕ}
local_atom "frame" => (pub 0).val
local_atom "table" => bases origin t.cube.cables t.cube.cells D₀.entries
local_atom "ctl" => controlsBase origin t.cube.cables t.cube.cells D₀.entries (D₀.teams*D₀.sites)
variable (team : Fin (R+1)) (host : Fin D₀.entries → Fin t.cube.cells) (source : Fin D₀.entries → ReportBundle)
    {b gap : ℕ} {ownedPub : Arg → Word w} {ownedMac : TeamOpcode.Macros w 8} {ownedReg : Bank w} {out : Memory w}
local_atom "prog" => t.openInputs team.val frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites)
  D₀.entries b host (ReportBundle.header ∘ source)
local_atom "pre" => t.controlRows team.val frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites)
local_atom "groups" => t.bundleLayout frame ctl D₀.entries


open SignedTaskArena FragmentRows GeometryAdvice
variable {fresh fieldHeader gates outputs bitWidth descriptorColumn : ℕ}
local_atom "tapeStart" => Allocation.dest fresh fieldHeader gates outputs bitWidth
local_atom "report₀" => reportLayout t.before t.after frame ctl t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local_atom "dirs" => SignedTaskArena.GeometryDirectories.mk t.p.sorted t.p.padded t.p.stops t.p.bundlePayload t.p.bundleInverse
variable (counts : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)
local_atom "cs₀" => directoryCells groups pre report₀ host source
  (grouped groups host source (OpenSuffix.hostImage frame (readings out))) counts

set_option maxRecDepth 7000
set_option maxHeartbeats 2200000


local_atom "baseRAM" => readings site.geometry

omit [Fintype P] [Fintype A] in
/-- Extract all physical control and geometry fields of a reached candidate
before launching its sparse encoder. The source is the opened host, and the
output is this very report return. -/
theorem CandidateSite.issued_report_geometry
    {supplied : Fin t.cube.cells → ℕ}
    (control : FrozenControlEntry t prog frame (ownedPub 0).val ctl (Bases.ends table) w supplied
      (readings site.receipt.history.dataInput) (readings out))
    (place : (privateLayout frame origin t.cube.cables t.cube.cells D₀.entries D₀.description gap).Image
      (readings site.geometry) D₀.entries (readings site.middle))
    (lo : frame+112≤receivingBase) (storage : receivingBase+7*D₀.candidates≤origin)
    (advance : Returns SignedPrep.controls ownedPub ownedMac ownedReg out)
    {banks : CellBanks.Layout} {q : ReportCursor} {description : ℕ}
    (alloc : ReportAllocation t.before t.after banks report₀ cs₀ q) (seed : PreparedReportInput ownedPub advance.val.2.2 cs₀ q description)
    (report : Returns prepareCellReports ownedPub ownedMac advance.val.2.1 advance.val.2.2)
    (dest : origin=tapeStart) (start : frame+112 ≤ fresh) (cap : t.cube.cells≤t.p.report.cells)
    (total : t.cube.cables*3+(Packing.RoutingOutputs.count t.cube.cables t.cube.cells D₀.entries (D₀.teams*D₀.sites)+
      ((t.cube.cells+(D₀.entries+t.cube.cells))+(37+(descriptorColumn+2*t.p.padded)))) ≤ outputs)
    (cube : t.cube.header.header=Allocation.stop fresh fieldHeader gates outputs bitWidth w)
    (sorted : t.p.sorted=ctl+37+descriptorColumn) (ranks : (dirs).MarkerBounds t.cube.cells (readings site.geometry))
    (bank : banks.bankStart=t.cube.cellBank) (stride : banks.stride=t.cube.cellStride)
    (room : t.OpenRoom frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites) D₀.entries (2^b) w)
    (original : baseRAM (frame+30)=w ∧ baseRAM (frame+14)=t.before.limit ∧ baseRAM (frame+89)=(t.tasks 0 0 0 0).tasks)
    : IssuedGeometry t team.val (ownedPub 0).val (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites)
      w (readings site.geometry) (grouped groups host source (OpenSuffix.hostImage frame (readings out)))
      (readings advance.val.2.2) (readings report.val.2.2) := by
  have outer := site.task_header_inputs N t cell recv size raw place lo (by omega) original
  have boot := control.writerOpenFields t host (ReportBundle.header ∘ source)
  have scalars := control.reported_fields t host (ReportBundle.header ∘ source) boot outer.1 outer.2.1 outer.2.2
    room advance report seed alloc bank
  have geometry := site.report_task_geometry N t cell recv size raw team host source counts control place lo storage
    advance alloc seed report dest start cap total cube sorted ranks bank stride
  have opened := site.opened_original_packet N t cell recv size raw team host source control place lo storage advance
  rw [control.frame]
  exact ⟨opened.1,opened.2,scalars.1,scalars.2.1,scalars.2.2.1,scalars.2.2.2.1,
    scalars.2.2.2.2.1,scalars.2.2.2.2.2,geometry.1,geometry.2⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReturnedIssuedGeometry.lean
section

/-! # The source-specific marked geometry at an actual returned candidate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Physical MeanChoice GroupWeights LabelIndex Tally
open TeamContraction JointHeader LocalRow Transmission VPVNP.BurstRAM PackedHistoryCircuit
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open scoped Classical

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout} {fields : (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {f : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {owner : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
    (site : ∀ u, CandidateSite (X:=X) t.cube d pp lp raw owner
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receiving (pins u) (fields u) (f u) (guess u) (pub u) (mac u) (reg u) (mem u)
      resides keyID sizes N cell recv size)
    (origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "base(" u ")" => (pub u 0).val
local notation3 (prettyPrint := false) "tables(" u ")" => bases (origin u) t.cube.cables t.cube.cells d.entries
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local_atom "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d ((Nat.succ_pos 1).trans_le (site 0).input.alphabet)
local_atom "owns" => greedyOwner R t.cube.b t.cube.s label recv size
variable {cb lb polyWord outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields ns t.cube.cables np t.cube.cells cb lb polyWord σ) {x : Fin (R+1) → σ → Bool}
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) (bank : Fin (R+1) → Fin d.entries → ℕ → Bool)
    {b gap : ℕ} (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))
local notation3 (prettyPrint := false) "bodyAt(" u ")" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (bank u j)
local_atom "frozen" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false)
local_atom "key" => fun v : N.Site => (cell v).val
local_atom "aux" => fun v : N.Site => Site.size (state v)
local notation3 (prettyPrint := false) "report(" u ")" => reportLayout t.before t.after (base(u)) (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local_atom "source" => routedSourceReports t.cube N cell owns slot label (fun u => report(u))
  host frozen (fun c => suppliedSize N key c) (fun c => guessedSize N key c+siteSize N key c aux)
local notation3 (prettyPrint := false) "prog(" u ")" => t.openInputs (u).val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs
  (d.teams*d.sites) d.entries b host hdr
local notation3 (prettyPrint := false) "rows(" u ")" => t.controlRows (u).val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites)

variable {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}
    (counts : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)
local notation3 (prettyPrint := false) "ret(" u ")" => OpenSuffix.hostImage (base(u)) (readings (out u))
local notation3 (prettyPrint := false) "cs(" u ")" => directoryCells (t.bundleLayout (base(u)) (ctl(u)) d.entries)
  (rows(u)) (report(u)) host (bodyAt(u)) (grouped (t.bundleLayout (base(u)) (ctl(u)) d.entries) host (bodyAt(u)) (ret(u))) (counts u)
local notation3 (prettyPrint := false) "roster(" u "," c ")" => (Packing.BundleDirectory.sourceRows host (c).val).map (bodyAt(u))


open SignedTaskArena FragmentRows GeometryAdvice
local_atom "directories" => SignedTaskArena.GeometryDirectories.mk
  t.p.sorted t.p.padded t.p.stops t.p.bundlePayload t.p.bundleInverse
set_option maxRecDepth 6500
set_option maxHeartbeats 2600000

/-- Every actual control and report return on the recovered source reads the
emitted owner's original frame, public packet, descriptor ranks and host banks.
The supplied rows are those from the reached source's native storage. -/
theorem ReturnedCandidateReports.issuedGeometry {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (actual : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F
      original live host hdr body factors bank (b:=b) (gap:=gap) slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) counts (outputs:=outputs) (x:=x) q)
    (u : Fin (R+1))
    (advance : Returns SignedPrep.controls (ep u) (em u) (er u) (out u))
    (reportRun : Returns prepareCellReports (ep u) (em u) advance.val.2.1 advance.val.2.2)
    {banks : CellBanks.Layout} {cur : ReportCursor} {desc : ℕ}
    (alloc : ReportAllocation t.before t.after banks (report(u)) (cs(u)) cur)
    (seed : PreparedReportInput (ep u) advance.val.2.2 (cs(u)) cur desc)
    (startBank : banks.bankStart=t.cube.cellBank) (stride : banks.stride=t.cube.cellStride)
    {fresh fieldHeader gates words bitWidth column : ℕ}
    (dest : origin u=Allocation.dest fresh fieldHeader gates words bitWidth)
    (start : base(u)+112≤fresh) (cap : t.cube.cells≤t.p.report.cells)
    (whole : t.cube.cables*3+(Packing.RoutingOutputs.count t.cube.cables t.cube.cells d.entries (d.teams*d.sites)+
      ((t.cube.cells+(d.entries+t.cube.cells))+(37+(column+2*t.p.padded)))) ≤ words)
    (top : t.cube.header.header=Allocation.stop fresh fieldHeader gates words bitWidth w)
    (sorted : t.p.sorted=ctl(u)+37+column)
    (markers : (directories).MarkerBounds t.cube.cells (readings (site u).geometry))
    (boot : readings (site u).geometry (base(u)+30)=w ∧ readings (site u).geometry (base(u)+14)=t.before.limit ∧
      readings (site u).geometry (base(u)+89)=(t.tasks 0 0 0 0).tasks) :
    let sourceWords := grouped (t.bundleLayout (base(u)) (ctl(u)) d.entries) host (bodyAt(u)) (ret(u))
    IssuedGeometry t u.val (ep u 0).val (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites) w
      (readings (site u).geometry) sourceWords (readings advance.val.2.2) (readings reportRun.val.2.2) := by
  exact (site u).issued_report_geometry N t cell recv size raw u host (bodyAt(u)) (counts u)
    (actual.opened.2 u) (actual.place u) (actual.low u) (actual.reserve u) advance alloc seed reportRun
    dest start cap whole top sorted markers startBank stride (actual.space u) boot

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalIssuedGeometryOnPrefix.lean
section

/-! # The returned candidate's control frame on the original joint prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Physical MeanChoice GroupWeights LabelIndex Tally
open TeamContraction JointHeader LocalRow Transmission VPVNP.BurstRAM PackedHistoryCircuit
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open scoped Classical

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout} {fields : (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {f : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {owner : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
    (site : ∀ u, CandidateSite (X:=X) t.cube d pp lp raw owner
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receiving (pins u) (fields u) (f u) (guess u) (pub u) (mac u) (reg u) (mem u)
      resides keyID sizes N cell recv size)
    (origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "base(" u ")" => (pub u 0).val
local notation3 (prettyPrint := false) "tables(" u ")" => bases (origin u) t.cube.cables t.cube.cells d.entries
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local_atom "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d ((Nat.succ_pos 1).trans_le (site 0).input.alphabet)
local_atom "owns" => greedyOwner R t.cube.b t.cube.s label recv size
variable {cb lb polyWord outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields ns t.cube.cables np t.cube.cells cb lb polyWord σ) {x : Fin (R+1) → σ → Bool}
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) (bank : Fin (R+1) → Fin d.entries → ℕ → Bool)
    {b gap : ℕ} (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))
variable {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}
    (counts : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)

open CompactMachine CellMacro.Generator TeamContraction.JointHeader TeamContraction.ProcessorSlots
open SignedTaskArena Physical.NativeAssignments GeometryAdvice Evaluator.ScheduleClock

set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

variable {n : ℕ} (U : Fin (R+1) → PinStart SparseExterior.driver n w) (active : PinStart.JointPrefix t.id U)
    (u : Fin (R+1))

local_atom "V" => PinStart.visits t.id U (active u)
local_atom "mp" => (V).reports.val.2.2
local_atom "core" => (U u).pub
local_atom "code" => install SparseExterior.driver n (U u).routines
local_atom "sc" => FragmentRows.Layout.fromFrame (core 0).val (readings mp)
local_atom "steps" => (argumentVisitsEquiv core code (V).reports.val.2.1 mp).symm (V).arguments
local_atom "up" => receiving+7*d.candidates
local_atom "dst" => Allocation.dest up (site u).profile.length (site u).gates (site u).outputs (site u).width
local_atom "dataRows" => (d.directory pp lp).length


local notation3 (prettyPrint := false) "bodyAt(" u ")" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (bank u j)
local notation3 (prettyPrint := false) "report(" u ")" => reportLayout t.before t.after (base(u)) (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local_atom "nativeControl" => (V).controls.val.2.2
local_atom "input" => OpenSuffix.hostImage (base(u)) (readings (V).owned.val.2.2)
local_atom "sourceWords" => grouped (t.bundleLayout (base(u)) (ctl(u)) d.entries)
  host (bodyAt(u)) input
local_atom "scan" => t.controlRows u.val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites)
local_atom "rows₀" => directoryCells (t.bundleLayout (base(u)) (ctl(u)) d.entries) scan
  (report(u)) host (bodyAt(u)) sourceWords (counts u)
local_atom "directories" => SignedTaskArena.GeometryDirectories.mk
  t.p.sorted t.p.padded t.p.stops t.p.bundlePayload t.p.bundleInverse

/-- The returned source supplies the typed geometry on this arbitrary physical
prefix, including its original report memory and unchanged private packet
body. Only the public frame address and original owned memory are identified. -/
theorem ReturnedCandidateReports.issuedGeometryOnPrefix
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (actual : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F
      original live host hdr body factors bank (b:=b) (gap:=gap) slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) counts (outputs:=outputs) (x:=x) q)
    (pubAt : (ep u 0).val=(core 0).val) (owned : out u=(V).owned.val.2.2)

    {banks : CellBanks.Layout} {cur : ReportCursor} {desc : ℕ}
    (alloc : ReportAllocation t.before t.after banks (report(u)) rows₀ cur)
    (seed : PreparedReportInput core nativeControl rows₀ cur desc)
    (startBank : banks.bankStart=t.cube.cellBank) (stride : banks.stride=t.cube.cellStride)
    {fresh fieldHeader gates words bitWidth column : ℕ}
    (dest : origin u=Allocation.dest fresh fieldHeader gates words bitWidth)
    (start : base(u)+112≤fresh) (cap : t.cube.cells≤t.p.report.cells)
    (whole : t.cube.cables*3+(Packing.RoutingOutputs.count t.cube.cables t.cube.cells d.entries (d.teams*d.sites)+
      ((t.cube.cells+(d.entries+t.cube.cells))+(37+(column+2*t.p.padded)))) ≤ words)
    (top : t.cube.header.header=Allocation.stop fresh fieldHeader gates words bitWidth w)
    (sorted : t.p.sorted=ctl(u)+37+column)
    (markers : (directories).MarkerBounds t.cube.cells (readings (site u).geometry))
    (boot : readings (site u).geometry (base(u)+30)=w ∧ readings (site u).geometry (base(u)+14)=t.before.limit ∧
      readings (site u).geometry (base(u)+89)=(t.tasks 0 0 0 0).tasks) :
    IssuedGeometry t u.val (core 0).val (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites) w
      (readings (site u).geometry) sourceWords (readings nativeControl) (readings mp) := by
  have stage := actual.opened.2 u
  rw [pubAt,owned] at stage
  exact (site u).issued_report_geometry N t cell recv size raw u host (bodyAt(u)) (counts u)
    stage (actual.place u) (actual.low u) (actual.reserve u) (V).controls alloc seed (V).reports
    dest start cap whole top sorted markers startBank stride (actual.space u) boot

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCandidateReportTaskImage.lean
section

/-! # The marked source packet consumed by the issued report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Physical MeanChoice GroupWeights LabelIndex Tally
open TeamContraction JointHeader LocalRow Transmission VPVNP.BurstRAM PackedHistoryCircuit
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open scoped Classical

open GeometryAdvice

/-- Scalar operands and marker bounds of the selected source packet, all
read on its original profile RAM. -/
structure ReportTaskImage (task : SignedTaskArena.Layout) (entries activePorts base origin word : ℕ)
    (mem : ℕ → ℕ) : Prop where
  /-- Extents of the complete published packet, including the inverse ranks. -/
  extents : ∃ fresh cap gates outputs field column,
    origin=Allocation.dest fresh cap gates outputs field ∧ base+112≤fresh ∧
    task.cube.cells≤task.p.report.cells ∧
    task.cube.cables*3+(Packing.RoutingOutputs.count task.cube.cables task.cube.cells entries activePorts+
      ((task.cube.cells+(entries+task.cube.cells))+(37+(column+2*task.p.padded))))≤outputs ∧
    task.cube.header.header=Allocation.stop fresh cap gates outputs field word ∧
    task.p.sorted=controlsBase origin task.cube.cables task.cube.cells entries activePorts+37+column
  /-- Stored ranks in the selected descriptor section. -/
  markers : (SignedTaskArena.GeometryDirectories.mk task.p.sorted task.p.padded task.p.stops
    task.p.bundlePayload task.p.bundleInverse).MarkerBounds task.cube.cells mem
  /-- Early physical task words retained on this same memory. -/
  words : mem (base+30)=word ∧ mem (base+14)=task.before.limit ∧ mem (base+89)=(task.tasks 0 0 0 0).tasks

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout} {fields : (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {f : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {owner : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
    (site : ∀ u, CandidateSite (X:=X) t.cube d pp lp raw owner
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receiving (pins u) (fields u) (f u) (guess u) (pub u) (mac u) (reg u) (mem u)
      resides keyID sizes N cell recv size)
    (origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "base(" u ")" => (pub u 0).val
local notation3 (prettyPrint := false) "tables(" u ")" => bases (origin u) t.cube.cables t.cube.cells d.entries
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local_atom "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d ((Nat.succ_pos 1).trans_le (site 0).input.alphabet)
local_atom "owns" => greedyOwner R t.cube.b t.cube.s label recv size
variable {cb lb polyWord outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields ns t.cube.cables np t.cube.cells cb lb polyWord σ) {x : Fin (R+1) → σ → Bool}
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) (bank : Fin (R+1) → Fin d.entries → ℕ → Bool)
    {b gap : ℕ} (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))
variable {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}
    (counts : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)

open CompactMachine CellMacro.Generator TeamContraction.JointHeader TeamContraction.ProcessorSlots
open SignedTaskArena Physical.NativeAssignments GeometryAdvice Evaluator.ScheduleClock

set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

section OriginalReport

local notation3 (prettyPrint := false) "bodyAt(" u ")" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (bank u j)
local_atom "frozen" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false)
local_atom "key" => fun v : N.Site => (cell v).val
local_atom "aux" => fun v : N.Site => Site.size (state v)
local notation3 (prettyPrint := false) "report(" u ")" => reportLayout t.before t.after (base(u)) (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local_atom "source" => routedSourceReports t.cube N cell owns slot label (fun u => report(u))
  host frozen (fun c => suppliedSize N key c) (fun c => guessedSize N key c+siteSize N key c aux)
local notation3 (prettyPrint := false) "prog(" u ")" => t.openInputs (u).val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs
  (d.teams*d.sites) d.entries b host hdr
local notation3 (prettyPrint := false) "rows(" u ")" => t.controlRows (u).val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites)

local notation3 (prettyPrint := false) "ret(" u ")" => OpenSuffix.hostImage (base(u)) (readings (out u))
local notation3 (prettyPrint := false) "cs(" u ")" => directoryCells (t.bundleLayout (base(u)) (ctl(u)) d.entries)
  (rows(u)) (report(u)) host (bodyAt(u)) (grouped (t.bundleLayout (base(u)) (ctl(u)) d.entries) host (bodyAt(u)) (ret(u))) (counts u)

/-- The original local control and report visit already provide the physical
geometry used by its private argument, before an argument return exists. -/
theorem issuedGeometryOnReport
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (publication : CandidateReportPublication N t cell recv size raw site origin siteID portID F original live
      (outputs:=outputs) (x:=x) (b:=b) (gap:=gap))
    (opening : CandidateReportOpening N t cell recv size raw site origin state host hdr body factors slot q
      (b:=b) (ep:=ep) (em:=em) (er:=er) (out:=out))
    (u : Fin (R+1))
    (advance : Returns SignedPrep.controls (ep u) (em u) (er u) (out u))
    (reportRun : Returns prepareCellReports (ep u) (em u) advance.val.2.1 advance.val.2.2)
    {banks : CellBanks.Layout} {cur : ReportCursor} {desc : ℕ}
    (alloc : ReportAllocation t.before t.after banks (report(u)) (cs(u)) cur)
    (seed : PreparedReportInput (ep u) advance.val.2.2 (cs(u)) cur desc)
    (startBank : banks.bankStart=t.cube.cellBank) (stride : banks.stride=t.cube.cellStride)
    (packet : ReportTaskImage t d.entries (d.teams*d.sites) (base(u)) (origin u) w (readings (site u).geometry)) :
    let sourceWords := grouped (t.bundleLayout (base(u)) (ctl(u)) d.entries) host (bodyAt(u)) (ret(u))
    IssuedGeometry t u.val (ep u 0).val (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites) w
      (readings (site u).geometry) sourceWords (readings advance.val.2.2) (readings reportRun.val.2.2) := by
  obtain ⟨fresh,cap,gates,words,field,column,dest,low,fits,total,stop,sorted⟩ := packet.extents
  exact (site u).issued_report_geometry N t cell recv size raw u host (bodyAt(u)) (counts u)
    (opening.2 u) (publication.place u) (publication.low u) (publication.reserve u) advance alloc seed reportRun
    dest low fits total stop sorted packet.markers startBank stride (publication.space u) packet.words

end OriginalReport

variable {n : ℕ} (U : Fin (R+1) → PinStart SparseExterior.driver n w) (active : PinStart.JointPrefix t.id U)
    (u : Fin (R+1))

local_atom "V" => PinStart.visits t.id U (active u)
local_atom "mp" => (V).reports.val.2.2
local_atom "core" => (U u).pub
local_atom "code" => install SparseExterior.driver n (U u).routines
local_atom "sc" => FragmentRows.Layout.fromFrame (core 0).val (readings mp)
local_atom "steps" => (argumentVisitsEquiv core code (V).reports.val.2.1 mp).symm (V).arguments
local_atom "up" => receiving+7*d.candidates
local_atom "dst" => Allocation.dest up (site u).profile.length (site u).gates (site u).outputs (site u).width
local_atom "dataRows" => (d.directory pp lp).length


local notation3 (prettyPrint := false) "bodyAt(" u ")" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (bank u j)
local notation3 (prettyPrint := false) "report(" u ")" => reportLayout t.before t.after (base(u)) (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local_atom "nativeControl" => (V).controls.val.2.2
local_atom "input" => OpenSuffix.hostImage (base(u)) (readings (V).owned.val.2.2)
local_atom "sourceWords" => grouped (t.bundleLayout (base(u)) (ctl(u)) d.entries)
  host (bodyAt(u)) input
local_atom "scan" => t.controlRows u.val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites)
local_atom "rows₀" => directoryCells (t.bundleLayout (base(u)) (ctl(u)) d.entries) scan
  (report(u)) host (bodyAt(u)) sourceWords (counts u)
local_atom "directories" => SignedTaskArena.GeometryDirectories.mk
  t.p.sorted t.p.padded t.p.stops t.p.bundlePayload t.p.bundleInverse

/-- Before any sparse argument has been constructed, the earlier report
publication and reached opening already give its complete native geometry
on the original team's two consecutive control and report returns. -/
theorem issuedGeometryOnPublishedPrefix
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (publication : CandidateReportPublication N t cell recv size raw site origin siteID portID F original live
      (outputs:=outputs) (x:=x) (b:=b) (gap:=gap))
    (opening : CandidateReportOpening N t cell recv size raw site origin state host hdr body factors slot q
      (b:=b) (ep:=fun z => (U z).pub) (em:=fun z => install SparseExterior.driver n (U z).routines)
      (er:=fun z => (PinStart.visits t.id U (active z)).owned.val.2.1)
      (out:=fun z => (PinStart.visits t.id U (active z)).owned.val.2.2))
    {banks : CellBanks.Layout} {cur : ReportCursor} {desc : ℕ}
    (alloc : ReportAllocation t.before t.after banks (report(u)) rows₀ cur)
    (seed : PreparedReportInput core nativeControl rows₀ cur desc)
    (startBank : banks.bankStart=t.cube.cellBank) (stride : banks.stride=t.cube.cellStride)
    (packet : ReportTaskImage t d.entries (d.teams*d.sites) (base(u)) (origin u) w (readings (site u).geometry)) :
    IssuedGeometry t u.val (core 0).val (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites) w
      (readings (site u).geometry) sourceWords (readings nativeControl) (readings mp) := by
  exact issuedGeometryOnReport N t cell recv size raw site origin state siteID portID F original live
    host hdr body factors bank slot counts publication opening u (V).controls (V).reports alloc seed startBank stride packet

/-- On the original report and owned return, one geometry packet supplies
every descriptor bound and startup word used by the sparse argument. -/
theorem ReturnedCandidateReports.issuedGeometryFromPacket
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (actual : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F
      original live host hdr body factors bank (b:=b) (gap:=gap) slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) counts (outputs:=outputs) (x:=x) q)
    (pubAt : (ep u 0).val=(core 0).val) (owned : out u=(V).owned.val.2.2)

    {banks : CellBanks.Layout} {cur : ReportCursor} {desc : ℕ}
    (alloc : ReportAllocation t.before t.after banks (report(u)) rows₀ cur)
    (seed : PreparedReportInput core nativeControl rows₀ cur desc)
    (startBank : banks.bankStart=t.cube.cellBank) (stride : banks.stride=t.cube.cellStride)
    (packet : ReportTaskImage t d.entries (d.teams*d.sites) (base(u)) (origin u) w (readings (site u).geometry)) :
    IssuedGeometry t u.val (core 0).val (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites) w
      (readings (site u).geometry) sourceWords (readings nativeControl) (readings mp) := by
  obtain ⟨fresh,cap,gates,words,field,column,dest,low,fits,total,stop,sorted⟩ := packet.extents
  exact actual.issuedGeometryOnPrefix N t cell recv size raw site origin state siteID edgeID portID F original live
    host hdr body factors bank slot counts U active u pubAt owned alloc seed startBank stride
    dest low fits total stop sorted packet.markers packet.words

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReportTaskAtSite.lean
section

/-! # Transferring the returned source geometry to the original selected site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Packing VPVNP.BurstRAM

/-- Task, source directory, frame and original RAM determine the full packet
read at the physical site of a retained lookup. -/
theorem ReportTaskImage.atSite {w : ℕ} {task selected : SignedTaskArena.Layout}
    {directory installed : Directory.Layout} {frame base origin : ℕ} {site physical : Memory w}
    (same : task=selected) (dirs : directory=installed) (pointer : frame=base)
    (retained : site=physical)
    (packet : ReportTaskImage selected installed.entries (installed.teams*installed.sites)
      base origin w (readings physical)) :
    ReportTaskImage task directory.entries (directory.teams*directory.sites)
      frame origin w (readings site) := by
  cases same
  cases dirs
  cases pointer
  cases retained
  exact packet

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReturnedFundedGeometry.lean
section

/-! # The native geometry of the actually returned and reported candidate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Physical MeanChoice GroupWeights LabelIndex Tally
open TeamContraction JointHeader LocalRow Transmission VPVNP.BurstRAM PackedHistoryCircuit
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open scoped Classical

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout} {fields : (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {f : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {owner : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
    (site : ∀ u, CandidateSite (X:=X) t.cube d pp lp raw owner
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receiving (pins u) (fields u) (f u) (guess u) (pub u) (mac u) (reg u) (mem u)
      resides keyID sizes N cell recv size)
    (origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "base(" u ")" => (pub u 0).val
local notation3 (prettyPrint := false) "tables(" u ")" => bases (origin u) t.cube.cables t.cube.cells d.entries
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local_atom "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d ((Nat.succ_pos 1).trans_le (site 0).input.alphabet)
local_atom "owns" => greedyOwner R t.cube.b t.cube.s label recv size
variable {cb lb polyWord outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields ns t.cube.cables np t.cube.cells cb lb polyWord σ) {x : Fin (R+1) → σ → Bool}
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) (bank : Fin (R+1) → Fin d.entries → ℕ → Bool)
    {b gap : ℕ} (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))
local notation3 (prettyPrint := false) "bodyAt(" u ")" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (bank u j)
local_atom "frozen" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false)
local_atom "key" => fun v : N.Site => (cell v).val
local_atom "aux" => fun v : N.Site => Site.size (state v)
local notation3 (prettyPrint := false) "report(" u ")" => reportLayout t.before t.after (base(u)) (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local_atom "source" => routedSourceReports t.cube N cell owns slot label (fun u => report(u))
  host frozen (fun c => suppliedSize N key c) (fun c => guessedSize N key c+siteSize N key c aux)
local notation3 (prettyPrint := false) "prog(" u ")" => t.openInputs (u).val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs
  (d.teams*d.sites) d.entries b host hdr
local notation3 (prettyPrint := false) "rows(" u ")" => t.controlRows (u).val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites)

variable {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}
    (counts : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)
open CompactMachine
variable {n : ℕ} (U : Fin (R+1) → PinStart SparseExterior.driver n w)
    (active : PinStart.JointPrefix t.id U)
local notation3 (prettyPrint := false) "visit" u => PinStart.visits t.id U (active u)
variable {N t cell recv size raw site origin state siteID edgeID portID F original live host hdr body factors bank slot counts U active}
/-- The native control and report returns of this very candidate provide
all ten fields and address ranges of the sparse compiler, once its original
source's registered geometry packet is read. -/
theorem ReturnedCandidateReports.issuedGeometryAtOwnPacket
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (actual : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F
      original live host hdr body factors bank (b:=b) (gap:=gap) slot
      (ep:=fun z => (U z).pub) (em:=fun z => install SparseExterior.driver n (U z).routines)
      (er:=fun z => (visit z).owned.val.2.1) (out:=fun z => (visit z).owned.val.2.2) counts (outputs:=outputs) (x:=x) q)
    {u : Fin (R+1)}
    (packet : ReportTaskImage t d.entries (d.teams*d.sites) (base(u)) (origin u) w (readings (site u).geometry)) :
    IssuedGeometry t u.val ((U u).pub 0).val (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites) w
      (readings (site u).geometry)
      (grouped (t.bundleLayout (base(u)) (ctl(u)) d.entries) host (bodyAt(u))
        (OpenSuffix.hostImage (base(u)) (readings (visit u).owned.val.2.2)))
      (readings (visit u).controls.val.2.2) (readings (visit u).reports.val.2.2) := by
  have prepared := ReturnedCandidateReports.preparedOriginalRows N t cell recv size raw site origin state
    siteID edgeID portID F original live host hdr body factors bank slot counts U active actual u
  exact ReturnedCandidateReports.issuedGeometryFromPacket N t cell recv size raw site origin state
    siteID edgeID portID F original live host hdr body factors bank slot counts U active u actual rfl rfl
    prepared.1.2 prepared.1.1 rfl rfl packet

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReturnedFundedOpen.lean
section

/-! # Actual opening addresses and bounds of the funded report dispatch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Physical MeanChoice GroupWeights LabelIndex Tally
open TeamContraction JointHeader LocalRow Transmission VPVNP.BurstRAM PackedHistoryCircuit
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open scoped Classical


/-- The native frame, opener, scan windows and final address all refer to
one original returned owned memory and its chosen reader allocation. -/
structure IssuedOpenOperands (task : SignedTaskArena.Layout)
    (team frame source offsets ctl live ports sites bits w inputs guesses gates : ℕ)
    (home : Fin sites → Fin task.cube.cells) (hdr : Fin sites → BundleHeader) (owned : ℕ → ℕ) : Prop where
  frameEq : source=frame
  beforeHeader : frame+112≤task.cube.header.header
  headerWidth : (reportLayout task.before task.after source ctl task.p.parameters
    task.p.siteWidth task.p.bodyCap task.cube.stop).fieldWidth=task.p.siteWidth
  limit : task.endAddress w inputs guesses gates<2^w
  openRoom : task.OpenRoom frame offsets ctl live ports sites (2^bits) w
  openPlace : OpenSuffix.Placement (task.openInputs team frame offsets ctl live ports sites bits home hdr)
    task.cube task.before frame owned
  openReady : OpenSuffix.Ready (task.openInputs team frame offsets ctl live ports sites bits home hdr) frame owned w
  scanRoom : (task.controlRows team frame offsets ctl live ports).Room w

private theorem openedOperands {task : SignedTaskArena.Layout}
    {team frame source offsets ctl live ports sites bits w inputs guesses gates : ℕ}
    {home : Fin sites → Fin task.cube.cells} {hdr : Fin sites → BundleHeader} {initial owned : ℕ → ℕ}
    {supplied : Fin task.cube.cells → ℕ}
    (opened : FrozenControlEntry task (task.openInputs team source offsets ctl live ports sites bits home hdr)
      source frame ctl offsets w supplied initial owned)
    (room : task.OpenRoom source offsets ctl live ports sites (2^bits) w)
    (limit : task.endAddress w inputs guesses gates<2^w) :
    IssuedOpenOperands task team frame source offsets ctl live ports sites bits w inputs guesses gates home hdr owned := by
  have atFrame := opened.frame
  subst frame
  exact ⟨rfl,opened.frameEnd.trans ((Nat.le_add_right ctl 37).trans room.controlEnd),rfl,
    limit,room,opened.placement,opened.ready,room.controls_fit team⟩

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout} {fields : (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {f : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {owner : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
    (site : ∀ u, CandidateSite (X:=X) t.cube d pp lp raw owner
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receiving (pins u) (fields u) (f u) (guess u) (pub u) (mac u) (reg u) (mem u)
      resides keyID sizes N cell recv size)
    (origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "base(" u ")" => (pub u 0).val
local notation3 (prettyPrint := false) "tables(" u ")" => bases (origin u) t.cube.cables t.cube.cells d.entries
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local_atom "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d ((Nat.succ_pos 1).trans_le (site 0).input.alphabet)
local_atom "owns" => greedyOwner R t.cube.b t.cube.s label recv size
variable {cb lb polyWord outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields ns t.cube.cables np t.cube.cells cb lb polyWord σ) {x : Fin (R+1) → σ → Bool}
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) (bank : Fin (R+1) → Fin d.entries → ℕ → Bool)
    {b gap : ℕ} (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))
local notation3 (prettyPrint := false) "bodyAt(" u ")" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (bank u j)
local_atom "frozen" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false)
local_atom "key" => fun v : N.Site => (cell v).val
local_atom "aux" => fun v : N.Site => Site.size (state v)
local notation3 (prettyPrint := false) "report(" u ")" => reportLayout t.before t.after (base(u)) (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local_atom "source" => routedSourceReports t.cube N cell owns slot label (fun u => report(u))
  host frozen (fun c => suppliedSize N key c) (fun c => guessedSize N key c+siteSize N key c aux)
local notation3 (prettyPrint := false) "prog(" u ")" => t.openInputs (u).val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs
  (d.teams*d.sites) d.entries b host hdr
local notation3 (prettyPrint := false) "rows(" u ")" => t.controlRows (u).val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites)

variable {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}
    (counts : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)
open CompactMachine
variable {n : ℕ} (U : Fin (R+1) → PinStart SparseExterior.driver n w)
    (active : PinStart.JointPrefix t.id U)
local notation3 (prettyPrint := false) "visit" u => PinStart.visits t.id U (active u)
variable {N t cell recv size raw site origin state siteID edgeID portID F original live host hdr body factors bank slot counts U active}
/-- The original registered lookup supplies the opener's ready state,
allocated operand ranges, native frame equality and full reader highwater. -/
theorem ReturnedCandidateReports.openOperandsAtOwnDispatch
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (actual : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F
      original live host hdr body factors bank (b:=b) (gap:=gap) slot
      (ep:=fun z => (U z).pub) (em:=fun z => install SparseExterior.driver n (U z).routines)
      (er:=fun z => (visit z).owned.val.2.1) (out:=fun z => (visit z).owned.val.2.2) counts (outputs:=outputs) (x:=x) q)
    {u : Fin (R+1)}
    : IssuedOpenOperands t u.val ((U u).pub 0).val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs
      (d.teams*d.sites) d.entries b w actual.a actual.k actual.l host hdr (readings (visit u).owned.val.2.2) :=
  openedOperands (actual.opened.2 u) (actual.space u) actual.endFit

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalIssuedArgumentInitialization.lean
section

/-! # Constructing the private argument from the issued report and sparse emission -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock
open CellSparse CellSparse.Packet CellSparse.Packet.Source SiteWords CellPacket CellPacket.Supplement
open TypedTaskBuilder FragmentRows SignedTaskArena DiagonalTallyCellReports DiagonalTallyAllocation

variable {w n p d H description ctl offsets length : ℕ} {a : SignedTaskArena.Layout} {O E : Type}
    (G : SiteWords.Directory (Fin n) O (a.cube.cells+1)) (ptr : O → E) (base : ℕ → ℕ) (slot : O → ℕ)
    (fs : O → List Factor) {pub : Arg → Word w} {m : Memory w} {s : RoutingISA.Bank w} {mac : TeamOpcode.Macros w 8}
    {banks : CellBanks.Layout} {rl : ReportLayout} {reports : List (ReportCell rl)} {q : ReportCursor}
    (r : Returns prepareCellReports pub mac s m) {team live ports : ℕ}
set_option quotPrecheck false
local_atom "head" => readings pub 0
local_atom "mem" => readings r.val.2.2
local_atom "f" => FragmentRows.Layout.fromFrame head mem
local_atom "R" => a.controlRows team head offsets ctl live ports
local_atom "top" => descriptorBank (ctl+37) p
local_atom "pubRoom" => a.cube.cells+1+G.words.length+(a.cube.cells+1)≤2^p
local_atom "descRoom" => a.cube.cells+1+(Schema.coords (G.referenceRows ptr).length).length+(a.cube.cells+1)≤2^d


/-- The original packet, observed fragment directory and funded rows on each
real emission produce the private argument input for this sampled report. -/
theorem Published.argument_on_issued_report {args : E → ℕ}
    (out : Published G p d (ctl+37) H ptr args base) (addresses : ∀ i,args (ptr i)=slot i)
    (seed : PreparedReportInput pub m reports q description) (allocation : ReportAllocation a.before a.after banks rl reports q)
    (physical : banks.bankStart=a.cube.cellBank) {source : ℕ → ℕ}
    (issued : SignedPrep.IssuedGeometry a team head offsets ctl live ports w base source (readings m) mem)
    (fr : FragmentDirectoryInput pub r.val.2.2) (rowBound : fr.layout.count≤a.cube.maxRows)
    (cellCount : a.fragments.cells=fr.layout.cells) (cables : fr.layout.host.count=a.cube.cables)
    (layout : SparseGeometry a fr.layout offsets ctl) {u v k : ℕ} (limit : a.endAddress w u v k<2^w)
    (rank : (R).sorted=top ∧ (R).padded=2^d ∧ (R).stops=a.cube.cells+1+(Schema.coords (G.referenceRows ptr).length).length ∧
      top+2*(2^d)≤a.cube.header.header ∧ (∀ j : Fin (2^d), base (top+(2^d+j.val))<2^d) ∧
      DescriptorRanks (a.cube.cells+1) (R).stops d (R).sorted base)
    (room : (R).Room w)
    (originals : ∀ i,(a.cube.cellBank ≤ slot i ∧ slot i+description≤a.cube.stop) ∧
      H+(boxBody (fs i)).length≤description ∧ (boxBody (fs i)).length<2^H)
    (reportsAt : ∀ c : Fin a.cube.cells, ∃ b, G.reports c.castSucc=countFields b a.before.bound.gadgets a.before.bound.countWidth)
    (hn : 1≤length) (hw : 0<w) (hW : w≤length)
    (scratch : scratchWindow length≤a.p.scratchStride) (burst : burstWindow length≤a.p.burstStride)
    (actual : ∀ (e : SparseEmission a f r.val.2.2 (fr.loaded ▸ fr.fit) (fr.loaded ▸ cellCount))
      (first : Returns emitBucket pub mac r.val.2.1 r.val.2.2), e.bank=first.val.2.1 → e.output=first.val.2.2 →
      ReportArgumentEmission (a:=a) (p:=p) (d:=d) (H:=H) (length:=length) (description:=description) (ctl:=ctl)
        (offsets:=offsets) (team:=team) (live:=live) (ports:=ports) G ptr base slot fs reports q r e) :
    Nonempty (SignedPrep.ArgumentInput pub mac r.val.2.1 r.val.2.2) := by
  obtain ⟨sorted,padded,stops,table,ranks,ordered⟩ := rank
  rw [fr.loaded] at rowBound cellCount cables layout
  exact out.owned_report_argument_input G ptr base slot fs r addresses allocation seed (fr.loaded ▸ fr.fit)
    issued.pointer issued.controls issued.placement layout cables rowBound cellCount.symm limit issued.fields
    issued.wordWidth issued.callLimit issued.tasks issued.geometry issued.body physical seed.framePointer.symm
    sorted padded stops table ranks ordered room issued.grouped (a.finish_word_room limit).2.2.2
    (fun j => (originals j).1) (fun j => (originals j).2.1) (fun j => (originals j).2.2) reportsAt hn hw hW
    scratch burst actual

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end
