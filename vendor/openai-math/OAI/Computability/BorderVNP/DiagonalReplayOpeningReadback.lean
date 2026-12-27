-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalDispatchReportPhysicalFrame
import OAI.Computability.BorderVNP.DiagonalIssuedArgumentInitialization
import OAI.Computability.BorderVNP.DiagonalScheduledEmissionOwners
import OAI.Computability.BorderVNP.DiagonalBareTupleReportCut
import OAI.Computability.BorderVNP.DiagonalCandidateReturnedScan
import OAI.Computability.BorderVNP.DiagonalPinnedIssuedReportFrame
import OAI.Computability.BorderVNP.FragmentRowsSparseLaunch
import OAI.Computability.BorderVNP.DiagonalLocalPacketFinish
import OAI.Computability.BorderVNP.DiagonalSelectedLookupWriterLabel
import OAI.Computability.BorderVNP.DiagonalReferenceDeclaredGroup
import OAI.Computability.BorderVNP.DiagonalReturnedClaimClock
import OAI.Computability.BorderVNP.DiagonalSourcePhysicalReportCursor
import OAI.Computability.BorderVNP.DiagonalReturnedWriterReportFrame
import OAI.Computability.BorderVNP.DiagonalHostReportRectangles
import OAI.Computability.BorderVNP.DiagonalSignedDemandPacket
import OAI.Computability.BorderVNP.DiagonalCanonicalCandidateReplay

set_option Elab.async true

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalSignedPinnedArgumentCharge.lean
section

/-! # Select the genuine public schedule before charging a signed sparse call -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing PackedHistoryCircuit
open BorderVNP.Cube Cube.Physical Cube.Scatter Cube.TeamRows Scatter.Assignment DiagonalTallyPacketEmit
open FiniteEvaluator Evaluator SignedPrep Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit
open Packing.Directory CellAddressPhysical Cube.MeanChoice Cube.LabelIndex Cube.NativeIntervals Cube.HostScatter
open TeamContraction.JointHeader CubeHeaderInstall LocalRow Physical.NativeAssignments
open Diagonal.ExternalSew.Fragments
open RoutingISA.Evaluator.ScheduleClock FiniteEvaluator.OpenSuffix DiagonalTallyCellReports CellMacro.Generator CellDispatch
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500

variable {R r t pins₀ link inner e₀ w : ℕ} {Edge : Type} {G : Wiring R r t pins₀ link inner e₀ Edge}
variable {pin : Fin pins₀ → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {histDir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {ownedOrigin ownedStride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L histDir pp lp owner ownedOrigin ownedStride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable (u : Fin (R+1))
variable {D s n d k b : ℕ} {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
    {task : SignedTaskArena.Layout} (dir : Directory.Layout) (N : Network D P bits) (cell : N.Site → Fin task.cube.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin n)
    (F : Fields s task.cube.cables n task.cube.cells d k b σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (wordFit : b ≤ w) (positive : 0<task.cube.cells)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ j,bits (live j)=dir.block) (bounds : dir.DestinationBounds)
    (base origin gap : ℕ) (before mid : Memory w)

local_atom "pub" => (H u).pub
local_atom "head" => (pub 0).val
local_atom "pr" => privateLayout head origin task.cube.cables task.cube.cells dir.entries dir.description gap
local_atom "tables" => bases origin task.cube.cables task.cube.cells dir.entries
local_atom "placedOriginal" => ISA.placement (readings mid) (pr).raw
local_atom "placedLive" => ISA.placement (readings mid) (tables).livePairs
local_atom "rows" => dir.directory placedOriginal placedLive
local_atom "published" => readings (ISA.publish mid head base rows)
local_atom "geometry" => LabelIndex.layout head published
local_atom "list" => NativeDemands.rows N cell edgeID portID dir original live gap
local_atom "recv" => NativeDemands.receiver N cell edgeID portID dir original live gap bounds

local_atom "width₀" => fun i : Fin (list).length => list[i.val].width

variable {decl : LengthDeclaration task.cube.n task.cube.header.d}
variable {group : Fin task.cube.header.d → Fin (R+1)}

variable {template : DiagonalTallyPacketEmit.Frame} {id : TableEntry task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s → ℕ} {count : ℕ}

variable (U : Fin (R+1) → PinStart SparseExterior.driver e₀ w)
    (active : PinStart.JointPrefix id U)
local_atom "owned" => PinStart.ownedVisits (ar:=task.cube) U active
local_atom "v" => PinStart.visits id U (active u)
local_atom "il" => signedChooserLayout task.cube head origin
variable (alphabet : 0<task.cube.header.d)
local_atom "lab" => meanPackedLabel N cell recv width₀ (List.finRange task.cube.cells) task.cube.n task.cube.header.d alphabet
local_atom "who" => greedyOwner (blocks:=task.cube.header.blocks) (K:=task.cube.K) (h:=task.cube.h) R task.cube.b task.cube.s lab recv width₀
local_atom "entryMem" => Packing.Directory.ISA.publish mid head base rows

local_atom "nativePub" => (U u).pub
local_atom "nativeHead" => (nativePub 0).val
local_atom "afterArg" => (v).reports.val.2.2
local_atom "lib" => CompactMachine.install SparseExterior.driver e₀ (U u).routines
local_atom "parts" => (argumentVisitsEquiv nativePub lib (v).reports.val.2.1 afterArg).symm (v).arguments

include net ids wireFit hk wordFit positive liveWidth in
/-- Choose the public schedule first on this prefix. The cost law then holds
for every private sparse source and authentic report on that same ownership
table, including sources that later fail the private test. -/
theorem SharedWriters.signed_pinned_argument_bound
    {I : Type} [Fintype I] {sc : I → Fin task.cube.cells} {sid : I ↪ ℕ} {sw : I → ℕ} {sourcePins}
    (write : SlottedWriter task.cube dir placedOriginal placedLive sourcePins pub mid base sc sid sw)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings before))
    (place : (pr).Image (readings before) dir.entries (readings mid)) (fit : (pr).Fits w (readings before))
    (hdr : Header head origin task.cube.cables task.cube.cells dir.entries (readings before))
    (scratch : base+7*dir.candidates≤origin) (originFits : origin<2^w)
    (teams : dir.teams≤2^w) (procs : dir.processors≤2^w) (fields : dir.fields≤2^w) (literal : dir.literal<2^w)
    (cells : task.cube.cells≤2^w) (stride : task.cube.cellStride≤2^w) (below : origin+3*task.cube.cables≤task.cube.header.header)
    {bf : BroadcastFrame} {old : Fin 81 → Word w} {fresh gates outputs width off ell controls X : ℕ}
    {inputBits : List Bool} {claims : List (List Bool)} {pad : ℕ} {raw : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    (room : PinnedRawInput (ar:=task.cube) (D:=dir) (pp:=placedOriginal) (lp:=placedLive) («pub»:=pub) (slotted:=mid) (base:=base)
      bf old fresh gates outputs width off ell controls inputBits claims pad raw R X)
    (writer : SharedWriters f g src) (symbols : SymbolFrame g (src anchor) task.cube.header.blocks task.cube.K task.cube.h decl group)
    (handoff : OwnedHandoff f g src task.cube decl group template id count owned)
    (q : NativeAssignments.Routed (b:=task.cube.b) (s:=task.cube.s) who)
    (receipt : ObservedOwned task.cube decl group owned who (f.receivedRows g group) q)
    (decoded : (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) raw.1),
      fun pair j => readCode (task.cube.header.cap+1) (raw.2 pair j))=decl)
    {reg rt : Bank w} {last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory task.cube.n (Cube.Tally.selectorWidth task.cube.n task.cube.K task.cube.h) pub (H u).macros reg entryMem es rt last)
    (ready : DataReady pub W.dataInput) (records : (DataWriter.layout (readings pub) (readings W.dataInput)).output=task.cube.records)
    (source : src u=readings W.sharedInput)
    (templateFit : LocalRow.templateLimit task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s<2^w)
    (site : bf.team=u.val)
    (cap : ∀ pair, load (cablePair (NativeDemands.cableOrder N cell edgeID) (crossSrc N cell) (crossDst N cell) lab)
      (crossWidth N cell ∘ (NativeDemands.cableOrder N cell edgeID).symm) pair ≤ task.cube.header.blocks*(task.cube.h*task.cube.b)) :
    ∃ z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub (H u).macros reg entryMem,
      let prof := powerHeaderImage task.cube bf.dst (readings z.val.2.2)
      let ws := weightLayout task.cube nativeHead decl.1.val
      let ts := teamLayout task.cube R
      let sizes := LabelIndex.layout nativeHead published
      GroupWeights.PhysicalImage ws prof task.cube.header.blocks task.cube.b task.cube.K task.cube.h decl lab recv width₀ ∧
      (sizes.cells=task.cube.cells ∧ sizes.cableCount=task.cube.cables ∧ sizes.deliveryCount=(rows).length ∧ sizes.labels=task.cube.alphabet) ∧
      ∃ scheduled, GroupWeights.ScheduleResult ws ts prof scheduled ∧
        CubeArena.DirectoryImage task.cube nativeHead controls decl.1 R prof scheduled (readings W.dataInput) ∧
        (TeamBudget.Layout.mk (R+1) X task.cube.teamTotals).Passes scheduled ∧
        ∀ (packetBits depthP depthD originalTeams parameters expBits fixedTicks : ℕ)
          (box : Fin dir.entries → Fin task.cube.cells) (body : Fin dir.entries → BottomReports.BundleHeader),
          let stage := task.openInputs u.val nativeHead (tables).ends controls (tables).livePairs
            (dir.teams*dir.sites) dir.entries packetBits box body
          1≤task.cube.K → 0<w → 1≤dir.description → ((CubeConstants.install id).slots ≤ fixedTicks) →
          Ready stage nativeHead (readings (v).owned.val.2.2) w →
          ∀ fr : FragmentDirectoryInput nativePub afterArg,
            fr.layout.host.count=task.cube.cables → fr.layout.count ≤ sizes.deliveryCount → fr.layout.cells ≤ sizes.cells →
            ∀ (Site E I P : Type) [Fintype P] (native : PinStart.SparseSource id U (active u))
              (S : SparseReportSources Site E I P task.cube decl lab recv width₀ scheduled u.val dir.description
                depthP depthD originalTeams parameters expBits native.source fr.layout (readings afterArg) stage.control (readings (parts).1.val.2.2)),
              ProducedRoster task stage.control (readings (parts).1.val.2.2) S.places S.geometry S.extra native.source →
              ∀ cursor : ReportCursor, PreparedReportInput nativePub (v).controls.val.2.2 S.reportRows cursor dir.description →
              let input := PinStart.afterRoute id U (active u)
              traceCost input.val.1+privateDirectoryTicks nativePub input.val.2.2 ≤
                fixedTicks+
                argumentDirectory task.cube.cells dir.entries+
                32*descriptorTicks sizes published (task.cube.alphabet-1) (task.cube.n+1) ws ts+
                (82*sizes.cableCount+cubeCoefficient task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s
                  (Cube.Tally.argumentWidth task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s)*(task.cube.alphabet^2+X+1))+
                cellWork w (2^depthP+2^depthD) (originalTeams*(parameters*expBits)) X := by
  obtain ⟨z,image,⟨scheduled,sched,dirs,pass⟩,padding,occupied⟩ :=
    writer.signed_pinned_argument_rows u dir N cell aux siteID edgeID portID F x net ids wireFit hk wordFit positive
      original live liveWidth bounds base origin gap before mid U active alphabet write img place fit hdr scratch originFits
      teams procs fields literal cells stride below room symbols handoff q receipt decoded W ready records source templateFit site cap
  have frame : nativeHead=head := congrFun (congrArg readings (handoff.pub u)) 0
  obtain ⟨_,edges,_,_,cellsAt,_⟩ := signed_published_cable_rows task.cube dir N cell aux siteID edgeID portID F x
      net ids wireFit hk wordFit positive original live liveWidth bounds pub base origin gap before mid write img place fit hdr scratch originFits
      teams procs fields literal cells stride
  have largest : task.cube.alphabet<2^w := by
    have big : task.cube.alphabet ≤ task.cube.alphabet^2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_right _ (pow_pos alphabet _)
    have limit := room.arena
    obtain ⟨_,_,_,_,_,_,_,_⟩ := task.cube.writer_order
    omega
  have labels := room.boot.arenaOperand task.cube old fresh inputBits.length gates outputs width off ell
    (k:=56) (value:=task.cube.alphabet) rfl largest
  have shape : (LabelIndex.layout nativeHead published).cells=task.cube.cells ∧
      (LabelIndex.layout nativeHead published).cableCount=task.cube.cables ∧
      (LabelIndex.layout nativeHead published).deliveryCount=(rows).length ∧
      (LabelIndex.layout nativeHead published).labels=task.cube.alphabet := by
    rw [frame]
    refine ⟨cellsAt,edges,?_,labels⟩
    change (Packing.Directory.ISA.publish mid head base rows (head+9)).val=(rows).length
    rw [Packing.Directory.ISA.publish,Function.update_self]
    have lengthBound := dir.directory_length_le placedOriginal placedLive
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨z,image,shape,scheduled,sched,dirs,pass,?_⟩
  intro packetBits depthP depthD originalTeams parameters expBits fixedTicks box body stage copies hw descPositive bound
    openReady fr fc frRows frCells Site E I P instanceP native S roster cursor seed
  exact SharedWriters.arguments_on_joint_prefix (a:=task) (f:=f) (q:=q)
    (width:=Cube.Tally.argumentWidth task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s) U active u
    writer symbols handoff receipt sched image pass copies hw descPositive bound _ padding occupied openReady fr
    (LabelIndex.layout nativeHead published) published (task.cube.alphabet-1) (task.cube.n+1)
    shape.2.1 fc frRows frCells native roster S cursor seed

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenPinnedArgumentData.lean
section

/-! # The elected argument window at the actual signed publication -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing PackedHistoryCircuit
open BorderVNP.Cube Cube.Physical Cube.Scatter Cube.TeamRows Scatter.Assignment DiagonalTallyPacketEmit
open FiniteEvaluator Evaluator SignedPrep Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit
open Packing.Directory CellAddressPhysical Cube.MeanChoice Cube.LabelIndex Cube.NativeIntervals Cube.HostScatter
open TeamContraction.JointHeader CubeHeaderInstall LocalRow Physical.NativeAssignments
open Diagonal.ExternalSew.Fragments
open RoutingISA.Evaluator.ScheduleClock FiniteEvaluator.OpenSuffix DiagonalTallyCellReports CellMacro.Generator CellDispatch
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 5500

variable {R r t pins₀ link inner e₀ w : ℕ} {Edge : Type} {G : Wiring R r t pins₀ link inner e₀ Edge}
variable {pin : Fin pins₀ → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {histDir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {ownedOrigin ownedStride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L histDir pp lp owner ownedOrigin ownedStride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable (u : Fin (R+1))
variable {D s n d k b : ℕ} {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
    {task : SignedTaskArena.Layout} (dir : Directory.Layout) (N : Network D P bits) (cell : N.Site → Fin task.cube.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin n)
    (F : Fields s task.cube.cables n task.cube.cells d k b σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (wordFit : b ≤ w) (positive : 0<task.cube.cells)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ j,bits (live j)=dir.block) (bounds : dir.DestinationBounds)
    (base origin gap : ℕ) (before mid : Memory w)

local_atom "pub" => (H u).pub
local_atom "head" => (pub 0).val
local_atom "pr" => privateLayout head origin task.cube.cables task.cube.cells dir.entries dir.description gap
local_atom "tables" => bases origin task.cube.cables task.cube.cells dir.entries
local_atom "placedOriginal" => ISA.placement (readings mid) (pr).raw
local_atom "placedLive" => ISA.placement (readings mid) (tables).livePairs
local_atom "rows" => dir.directory placedOriginal placedLive
local_atom "published" => readings (ISA.publish mid head base rows)
local_atom "geometry" => LabelIndex.layout head published
local_atom "list" => NativeDemands.rows N cell edgeID portID dir original live gap
local_atom "recv" => NativeDemands.receiver N cell edgeID portID dir original live gap bounds

local_atom "width₀" => fun i : Fin (list).length => list[i.val].width

variable {decl : LengthDeclaration task.cube.n task.cube.header.d}
variable {group : Fin task.cube.header.d → Fin (R+1)}

variable {template : DiagonalTallyPacketEmit.Frame} {id : TableEntry task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s → ℕ} {count : ℕ}

variable (U : Fin (R+1) → PinStart SparseExterior.driver e₀ w)
    (active : PinStart.JointPrefix id U)
local_atom "owned" => PinStart.ownedVisits (ar:=task.cube) U active
local_atom "v" => PinStart.visits id U (active u)
local_atom "il" => signedChooserLayout task.cube head origin
variable (alphabet : 0<task.cube.header.d)
local_atom "lab" => meanPackedLabel N cell recv width₀ (List.finRange task.cube.cells) task.cube.n task.cube.header.d alphabet
local_atom "who" => greedyOwner (blocks:=task.cube.header.blocks) (K:=task.cube.K) (h:=task.cube.h) R task.cube.b task.cube.s lab recv width₀
local_atom "entryMem" => Packing.Directory.ISA.publish mid head base rows

local_atom "nativePub" => (U u).pub
local_atom "nativeHead" => (nativePub 0).val
local_atom "afterArg" => (v).reports.val.2.2
local_atom "lib" => CompactMachine.install SparseExterior.driver e₀ (U u).routines
local_atom "parts" => (argumentVisitsEquiv nativePub lib (v).reports.val.2.1 afterArg).symm (v).arguments

include net ids wireFit hk wordFit positive liveWidth in
/-- Materialize a window on the exact memory returned by the sparse emitter,
while retaining the particular profile and assigned owner table used by all
subsequent report and tally phases. Its budget comparison is purely arithmetic. -/
theorem SharedWriters.frozen_pinned_argument_data
    {I : Type} [Fintype I] {sc : I → Fin task.cube.cells} {sid : I ↪ ℕ} {sw : I → ℕ} {sourcePins}
    (write : SlottedWriter task.cube dir placedOriginal placedLive sourcePins pub mid base sc sid sw)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings before))
    (place : (pr).Image (readings before) dir.entries (readings mid)) (fit : (pr).Fits w (readings before))
    (hdr : Header head origin task.cube.cables task.cube.cells dir.entries (readings before))
    (scratch : base+7*dir.candidates≤origin) (originFits : origin<2^w)
    (teams : dir.teams≤2^w) (procs : dir.processors≤2^w) (fields : dir.fields≤2^w) (literal : dir.literal<2^w)
    (cells : task.cube.cells≤2^w) (stride : task.cube.cellStride≤2^w) (below : origin+3*task.cube.cables≤task.cube.header.header)
    {bf : BroadcastFrame} {old : Fin 81 → Word w} {fresh gates outputs width off ell controls X : ℕ}
    {inputBits : List Bool} {claims : List (List Bool)} {pad : ℕ} {raw : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    (room : PinnedRawInput (ar:=task.cube) (D:=dir) (pp:=placedOriginal) (lp:=placedLive) («pub»:=pub) (slotted:=mid) (base:=base)
      bf old fresh gates outputs width off ell controls inputBits claims pad raw R X)
    (writer : SharedWriters f g src) (symbols : SymbolFrame g (src anchor) task.cube.header.blocks task.cube.K task.cube.h decl group)
    (handoff : OwnedHandoff f g src task.cube decl group template id count owned)
    (q : NativeAssignments.Routed (b:=task.cube.b) (s:=task.cube.s) who)
    (receipt : ObservedOwned task.cube decl group owned who (f.receivedRows g group) q)
    (decoded : (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) raw.1),
      fun pair j => readCode (task.cube.header.cap+1) (raw.2 pair j))=decl)
    {reg rt : Bank w} {last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory task.cube.n (Cube.Tally.selectorWidth task.cube.n task.cube.K task.cube.h) pub (H u).macros reg entryMem es rt last)
    (ready : DataReady pub W.dataInput) (records : (DataWriter.layout (readings pub) (readings W.dataInput)).output=task.cube.records)
    (source : src u=readings W.sharedInput)
    (templateFit : LocalRow.templateLimit task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s<2^w)
    (site : bf.team=u.val)
    (cap : ∀ pair, load (cablePair (NativeDemands.cableOrder N cell edgeID) (crossSrc N cell) (crossDst N cell) lab)
      (crossWidth N cell ∘ (NativeDemands.cableOrder N cell edgeID).symm) pair ≤ task.cube.header.blocks*(task.cube.h*task.cube.b)) :
    ∃ z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub (H u).macros reg entryMem,
      ∃ assigned : ℕ → ℕ,
      let prof := powerHeaderImage task.cube bf.dst (readings z.val.2.2)
      let sizes := LabelIndex.layout nativeHead published
      (sizes.cells=task.cube.cells ∧ sizes.cableCount=task.cube.cables ∧ sizes.deliveryCount=(rows).length ∧ sizes.labels=task.cube.alphabet) ∧
      CubeArena.DirectoryImage task.cube nativeHead controls decl.1 R prof assigned (readings W.dataInput) ∧
      ∀ (packetBits depthP depthD originalTeams parameters expBits fixedTicks : ℕ)
          (box : Fin dir.entries → Fin task.cube.cells) (body : Fin dir.entries → BottomReports.BundleHeader),
          let stage := task.openInputs u.val nativeHead (tables).ends controls (tables).livePairs
            (dir.teams*dir.sites) dir.entries packetBits box body
          1≤task.cube.K → 0<w → 1≤dir.description → ((CubeConstants.install id).slots ≤ fixedTicks) →
          Ready stage nativeHead (readings (v).owned.val.2.2) w →
          ∀ fr : FragmentDirectoryInput nativePub afterArg,
            fr.layout.host.count=task.cube.cables → fr.layout.count ≤ sizes.deliveryCount → fr.layout.cells ≤ sizes.cells →
            ∀ (emitted : ℕ → ℕ) (budget : ℕ), emitted=readings (parts).1.val.2.2 →
              let amount := fixedTicks+
                argumentDirectory task.cube.cells dir.entries+
                32*descriptorTicks sizes published (task.cube.alphabet-1) (task.cube.n+1)
                  (weightLayout task.cube nativeHead decl.1.val) (teamLayout task.cube R)+
                (82*sizes.cableCount+cubeCoefficient task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s
                  (Cube.Tally.argumentWidth task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s)*(task.cube.alphabet^2+X+1))+
                cellWork w (2^depthP+2^depthD) (originalTeams*(parameters*expBits)) X
              amount≤budget →
                ∃ window : PinStart.PublishedArgumentWindow task id U (u:=u) (active u) decl lab recv width₀ X dir.description depthP depthD
                  originalTeams parameters expBits (FragmentRows.Layout.fromFrame nativeHead (readings afterArg)) stage.control emitted budget,
                  window.profile=prof ∧ window.assigned=assigned := by
  obtain ⟨z,image,shape,assigned,schedule,dirs,pass,charge⟩ :=
    writer.signed_pinned_argument_bound u dir N cell aux siteID edgeID portID F x net ids wireFit hk wordFit positive
      original live liveWidth bounds base origin gap before mid U active alphabet write img place fit hdr scratch originFits teams
      procs fields literal cells stride below room symbols handoff q receipt decoded W ready records source templateFit site cap
  refine ⟨z,assigned,shape,dirs,?_⟩
  intro packetBits depthP depthD originalTeams parameters expBits fixedTicks box body stage copies hw descPositive idsBound
    openReady fr frCables frRows frCells emitted budget equal amount paid
  refine PinStart.PublishedArgumentWindow.of_emitted (A:=Fin (list).length) task id U u (active u) decl _ _ _
    X dir.description depthP depthD originalTeams parameters expBits stage.control emitted _ budget equal fr
    _ assigned schedule image pass ?_
  intro Site E I P finiteP native S production cursor seed
  have measured := charge packetBits depthP depthD originalTeams parameters expBits fixedTicks box body copies hw descPositive
    idsBound openReady fr frCables frRows frCells Site E I P native S production cursor seed
  exact measured.trans paid

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReturnedArgumentWindow.lean
section

/-! # The native sparse argument window on a returned ownership handoff -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing PackedHistoryCircuit
open BorderVNP.Cube Cube.Physical Cube.Scatter Cube.TeamRows Scatter.Assignment DiagonalTallyPacketEmit
open FiniteEvaluator Evaluator SignedPrep Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit
open Packing.Directory CellAddressPhysical Cube.MeanChoice Cube.LabelIndex Cube.NativeIntervals Cube.HostScatter
open TeamContraction.JointHeader CubeHeaderInstall LocalRow Physical.NativeAssignments
open Diagonal.ExternalSew.Fragments
open RoutingISA.Evaluator.ScheduleClock FiniteEvaluator.OpenSuffix DiagonalTallyCellReports CellMacro.Generator CellDispatch
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 5500

variable {R r t pins₀ link inner e₀ w : ℕ} {Edge : Type} {G : Wiring R r t pins₀ link inner e₀ Edge}
variable {pin : Fin pins₀ → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable (u : Fin (R+1))
variable {D s n d k b : ℕ} {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
    {task : SignedTaskArena.Layout} (dir : Directory.Layout) (N : Network D P bits) (cell : N.Site → Fin task.cube.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin n)
    (F : Fields s task.cube.cables n task.cube.cells d k b σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (wordFit : b ≤ w) (positive : 0<task.cube.cells)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ j,bits (live j)=dir.block) (bounds : dir.DestinationBounds)
    (base origin gap : ℕ) (before mid : Memory w)
variable (U : Fin (R+1) → PinStart SparseExterior.driver e₀ w)
    (active : PinStart.JointPrefix task.id U)
variable (incoming : Arg → Word w) (runtime : TeamOpcode.Macros w 8)
local_atom "pub" => incoming
local_atom "lib" => runtime
local_atom "head" => (pub 0).val
local_atom "pr" => privateLayout head origin task.cube.cables task.cube.cells dir.entries dir.description gap
local_atom "tables" => bases origin task.cube.cables task.cube.cells dir.entries
local_atom "placedOriginal" => ISA.placement (readings mid) (pr).raw
local_atom "placedLive" => ISA.placement (readings mid) (tables).livePairs
local_atom "rows" => dir.directory placedOriginal placedLive
local_atom "published" => readings (ISA.publish mid head base rows)
local_atom "geometry" => LabelIndex.layout head published
local_atom "list" => NativeDemands.rows N cell edgeID portID dir original live gap
local_atom "recv" => NativeDemands.receiver N cell edgeID portID dir original live gap bounds

local_atom "width₀" => fun i : Fin (list).length => list[i.val].width

variable {decl : LengthDeclaration task.cube.n task.cube.header.d}
variable {template : DiagonalTallyPacketEmit.Frame} {count : ℕ}
    {common : List Bool} {publicAt : HeaderExterior L common → Fin (R+1) → Arg → Word w}
    {macroAt : HeaderExterior L common → Fin (R+1) → TeamOpcode.Macros w 8}
    {regAt : HeaderExterior L common → Fin (R+1) → Bank w}
    {memAt : HeaderExterior L common → Fin (R+1) → Memory w}
    (frame : PreparationFrame G L task.cube decl common pin publicAt macroAt regAt memAt)
    (seen : HeaderExterior L common)
local_atom "owned" => PinStart.ownedVisits (ar:=task.cube) U active
local_atom "v" => PinStart.visits task.id U (active u)
local_atom "il" => signedChooserLayout task.cube head origin
variable (alphabet : 0<task.cube.header.d)
local_atom "lab" => meanPackedLabel N cell recv width₀ (List.finRange task.cube.cells) task.cube.n task.cube.header.d alphabet
local_atom "who" => greedyOwner (blocks:=task.cube.header.blocks) (K:=task.cube.K) (h:=task.cube.h) R task.cube.b task.cube.s lab recv width₀
local_atom "entryMem" => Packing.Directory.ISA.publish mid head base rows

local_atom "nativePub" => (U u).pub
local_atom "nativeHead" => (nativePub 0).val
local_atom "afterArg" => (v).reports.val.2.2
local_atom "parts" => (argumentVisitsEquiv nativePub (CompactMachine.install SparseExterior.driver e₀ (U u).routines) (v).reports.val.2.1 afterArg).symm (v).arguments

/-- The argument-window specification for one public bank and one macro
bank. Native visits, including the reported and emitted memories in the
window, are fixed independently of these two parameters. -/
def PreparationFrame.IssuedArgumentWindows : Prop :=
    ∀ {I : Type} [Fintype I] {sc : I → Fin task.cube.cells} {sid : I ↪ ℕ} {sw : I → ℕ} {sourcePins}
    (_ : SlottedWriter task.cube dir placedOriginal placedLive sourcePins pub mid base sc sid sw)
    (_ : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings before))
    (_ : (pr).Image (readings before) dir.entries (readings mid)) (_ : (pr).Fits w (readings before))
    (_ : Header head origin task.cube.cables task.cube.cells dir.entries (readings before))
    (_ : base+7*dir.candidates≤origin) (_ : origin<2^w)
    (_ : dir.teams≤2^w) (_ : dir.processors≤2^w) (_ : dir.fields≤2^w) (_ : dir.literal<2^w)
    (_ : task.cube.cells≤2^w) (_ : task.cube.cellStride≤2^w) (_ : origin+3*task.cube.cables≤task.cube.header.header)
    {bf : BroadcastFrame} {old : Fin 81 → Word w} {fresh gates outputs width off ell controls X : ℕ}
    {inputBits : List Bool} {claims : List (List Bool)} {pad : ℕ} {raw : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    (_ : PinnedRawInput (ar:=task.cube) (D:=dir) (pp:=placedOriginal) (lp:=placedLive) («pub»:=pub) (slotted:=mid) (base:=base)
      bf old fresh gates outputs width off ell controls inputBits claims pad raw R X)
    (_ : (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) raw.1),
      fun pair j => readCode (task.cube.header.cap+1) (raw.2 pair j))=decl)
    {initial : Memory w} (_ : initial=entryMem)
    {reg rt : Bank w} {last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory task.cube.n (Cube.Tally.selectorWidth task.cube.n task.cube.K task.cube.h) pub lib reg initial es rt last)
    (_ : DataReady pub W.dataInput) (_ : (DataWriter.layout (readings pub) (readings W.dataInput)).output=task.cube.records)
    (_ : frame.source seen u=readings W.sharedInput)
    (_ : LocalRow.templateLimit task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s<2^w)
    (_ : bf.team=u.val)
    (_ : ∀ pair, load (cablePair (NativeDemands.cableOrder N cell edgeID) (crossSrc N cell) (crossDst N cell) lab)
      (crossWidth N cell ∘ (NativeDemands.cableOrder N cell edgeID).symm) pair ≤ task.cube.header.blocks*(task.cube.h*task.cube.b)),
    ∃ z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub lib reg initial,
      ∃ assigned : ℕ → ℕ,
      let prof := powerHeaderImage task.cube bf.dst (readings z.val.2.2)
      let sizes := LabelIndex.layout nativeHead published
      (sizes.cells=task.cube.cells ∧ sizes.cableCount=task.cube.cables ∧ sizes.deliveryCount=(rows).length ∧ sizes.labels=task.cube.alphabet) ∧
      CubeArena.DirectoryImage task.cube nativeHead controls decl.1 R prof assigned (readings W.dataInput) ∧
      ∀ (packetBits depthP depthD originalTeams parameters expBits fixedTicks : ℕ)
          (box : Fin dir.entries → Fin task.cube.cells) (body : Fin dir.entries → BottomReports.BundleHeader),
          let stage := task.openInputs u.val nativeHead (tables).ends controls (tables).livePairs
            (dir.teams*dir.sites) dir.entries packetBits box body
          1≤task.cube.K → 0<w → 1≤dir.description → ((CubeConstants.install task.id).slots ≤ fixedTicks) →
          Ready stage nativeHead (readings (v).owned.val.2.2) w →
          ∀ fr : FragmentDirectoryInput nativePub afterArg,
            fr.layout.host.count=task.cube.cables → fr.layout.count ≤ sizes.deliveryCount → fr.layout.cells ≤ sizes.cells →
            ∀ (emitted : ℕ → ℕ) (budget : ℕ), emitted=readings (parts).1.val.2.2 →
              let amount := fixedTicks+
                argumentDirectory task.cube.cells dir.entries+
                32*descriptorTicks sizes published (task.cube.alphabet-1) (task.cube.n+1)
                  (weightLayout task.cube nativeHead decl.1.val) (teamLayout task.cube R)+
                (82*sizes.cableCount+cubeCoefficient task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s
                  (Cube.Tally.argumentWidth task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s)*(task.cube.alphabet^2+X+1))+
                cellWork w (2^depthP+2^depthD) (originalTeams*(parameters*expBits)) X
              amount≤budget →
                ∃ window : PinStart.PublishedArgumentWindow task task.id U (u:=u) (active u) decl lab recv width₀ X dir.description depthP depthD
                  originalTeams parameters expBits (FragmentRows.Layout.fromFrame nativeHead (readings afterArg)) stage.control emitted budget,
                  window.profile=prof ∧ window.assigned=assigned

local notation3 (prettyPrint := false) "windowsFor" "(" bank "," macros ")" =>
  PreparationFrame.IssuedArgumentWindows (u:=u) (dir:=dir) (N:=N) (cell:=cell) (siteID:=siteID) (edgeID:=edgeID)
    (portID:=portID) (F:=F) (x:=x) (original:=original) (live:=live) (bounds:=bounds) (base:=base)
    (origin:=origin) (gap:=gap) (before:=before) (mid:=mid) (U:=U) (active:=active) (incoming:=bank)
    (runtime:=macros) (frame:=frame) (seen:=seen) (alphabet:=alphabet)

include net ids wireFit hk wordFit positive liveWidth in
/-- Recover the actual public and macro banks by the same returned handoff
that identifies the physical owner route. Its writer and its published
program can now feed the original sparse visit's argument window. -/
theorem PreparationFrame.ReturnedOwnershipAt.pinned_argument_window
    (q : NativeAssignments.Routed (b:=task.cube.b) (s:=task.cube.s) who)
    (returned : frame.ReturnedOwnershipAt task seen ext template count q owned) :
    windowsFor((U u).pub,CompactMachine.install SparseExterior.driver e₀ (U u).routines) := by
  obtain ⟨H,f,writers,_,handoff,obs⟩ := returned
  let provide (bank : Arg → Word w) (macros : TeamOpcode.Macros w 8) := windowsFor(bank,macros)
  have staged : provide (H u).pub (H u).macros := by
    intro I _ sc sid sw sourcePins write img place fit hdr scratch originFits teams procs fields literal cells stride below
      bf old fresh gates outputs width off ell controls X inputBits claims pad raw room decoded initial publishedAt
      reg rt last es W ready records source templateFit site cap
    subst initial
    exact writers.frozen_pinned_argument_data u dir N cell aux siteID edgeID portID F x net ids wireFit hk wordFit
      positive original live liveWidth bounds base origin gap before mid U active alphabet write img place fit hdr
      scratch originFits teams procs fields literal cells stride below room (frame.frame seen) handoff q obs decoded
      W ready records source templateFit site cap
  have align : provide ((U u).pub) (CompactMachine.install SparseExterior.driver e₀ (U u).routines) =
      provide (H u).pub (H u).macros := congrArg₂ provide (handoff.pub u) (handoff.macros u)
  change provide ((U u).pub) (CompactMachine.install SparseExterior.driver e₀ (U u).routines)
  rw [align]
  exact @staged

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCandidateIssuedArgument.lean
section

/-! # The argument window on the retained native candidate and ownership route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing PackedHistoryCircuit
open BorderVNP.Cube Cube.Physical Cube.Scatter Cube.TeamRows Scatter.Assignment DiagonalTallyPacketEmit
open FiniteEvaluator Evaluator SignedPrep Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit
open Packing.Directory CellAddressPhysical Cube.MeanChoice Cube.LabelIndex Cube.NativeIntervals Cube.HostScatter
open TeamContraction.JointHeader CubeHeaderInstall LocalRow Physical.NativeAssignments
open Diagonal.ExternalSew.Fragments
open RoutingISA.Evaluator.ScheduleClock FiniteEvaluator.OpenSuffix DiagonalTallyCellReports CellMacro.Generator CellDispatch
open ProcessorSlots RoutingISA.CompactMachine
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 5500

variable {R r t pins₀ link inner e₀ w : ℕ} {Edge : Type} {G : Wiring R r t pins₀ link inner e₀ Edge}
variable {pin : Fin pins₀ → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable (u : Fin (R+1))
variable {D s n d k b : ℕ} {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
    {task : SignedTaskArena.Layout} (dir : Directory.Layout) (N : Network D P bits) (cell : N.Site → Fin task.cube.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin n)
    (F : Fields s task.cube.cables n task.cube.cells d k b σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (wordFit : b ≤ w) (positive : 0<task.cube.cells)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ j,bits (live j)=dir.block) (bounds : dir.DestinationBounds)
    (origin gap : ℕ)

variable (U : Fin (R+1) → PinStart SparseExterior.driver e₀ w) (active : PinStart.JointPrefix task.id U)
variable {decl : LengthDeclaration task.cube.n task.cube.header.d} {template : DiagonalTallyPacketEmit.Frame}
    {count : ℕ} {common : List Bool} {publicAt : HeaderExterior L common → Fin (R+1) → Arg → Word w}
    {macroAt : HeaderExterior L common → Fin (R+1) → TeamOpcode.Macros w 8}
    {regAt : HeaderExterior L common → Fin (R+1) → Bank w}
    {memAt : HeaderExterior L common → Fin (R+1) → Memory w}
    (frame : PreparationFrame G L task.cube decl common pin publicAt macroAt regAt memAt)
    (seen : HeaderExterior L common) (alphabet : 0<task.cube.header.d)

variable {X packetDim bankDim : ℕ} {word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    {owner : ℕ → Fin (R+1)} {group : Fin task.cube.header.d → Fin (R+1)} {guess : ℕ → Bool}
    (a : StartupArena) (slotTeam : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w packetDim)
    (bf : BroadcastFrame) (hdr : List Bool) (fields : Pins.ProcessorFields (a.operands slotTeam slot packet).layout)
    (bitsAt : Fin bankDim → Bool) {postPin : Bank w} {pinMem : Memory w}
    {I A : Type} [Fintype I] {host : I → Fin task.cube.cells} {keys : I ↪ ℕ} {sizes : I → ℕ}
    {dest : A → Fin task.cube.cells} {amount : A → ℕ}
    (site : CandidateSite (X:=X) task.cube dir (NativeDemands.privatePair N cell edgeID portID dir original live gap)
      (NativeDemands.livePair N cell edgeID portID dir original live gap) word owner decl group a.frame a.next
      (a.operands slotTeam slot packet).layout fields bf guess (U u).pub (CompactMachine.install SparseExterior.driver e₀ (U u).routines)
      postPin pinMem host keys sizes N cell dest amount)

local_atom "pub" => (U u).pub
local_atom "head" => (pub 0).val
local_atom "mac" => CompactMachine.install SparseExterior.driver e₀ (U u).routines
local_atom "pr" => privateLayout head origin task.cube.cables task.cube.cells dir.entries dir.description gap
local_atom "tabs" => bases origin task.cube.cables task.cube.cells dir.entries
local_atom "pp" => ISA.placement (readings site.middle) (pr).raw
local_atom "lp" => ISA.placement (readings site.middle) (tabs).livePairs
local_atom "list" => NativeDemands.rows N cell edgeID portID dir original live gap
local_atom "recv" => NativeDemands.receiver N cell edgeID portID dir original live gap bounds
local_atom "width₀" => fun i : Fin (list).length => list[i.val].width
local_atom "lab" => meanPackedLabel N cell recv width₀ (List.finRange task.cube.cells) task.cube.n task.cube.header.d alphabet
local_atom "who" => greedyOwner (blocks:=task.cube.header.blocks) (K:=task.cube.K) (h:=task.cube.h) R task.cube.b task.cube.s lab recv width₀
local_atom "v" => PinStart.visits task.id U (active u)
local_atom "afterArg" => (v).reports.val.2.2
local_atom "parts" => (argumentVisitsEquiv pub mac (v).reports.val.2.1 afterArg).symm (v).arguments

open RoutingISA.CompactMachine

include net ids wireFit hk wordFit positive liveWidth in
/-- At the same site as the actual publication and ownership return, construct the
argument-window witness for the sparse emitter's real returned memory. Its only
timing input is the uniform directory arithmetic for the frozen table, before a
particular return or its resulting label-index dimensions have been chosen. -/
theorem PreparationFrame.ReturnedOwnershipAt.candidate_issued_argument
    (publication : PublishedPin task dir N cell edgeID portID original live a slotTeam slot packet origin gap bf hdr
      fields pub mac bitsAt postPin pinMem site.geometryRegs site.geometry site.used site.profileCost)
    (image : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings site.geometry))
    (header : Header head origin task.cube.cables task.cube.cells dir.entries (readings site.geometry))
    (scratch : a.next+7*dir.candidates≤origin) (originFit : origin<2^w)
    (teams : dir.teams≤2^w) (processors : dir.processors≤2^w) (fieldCount : dir.fields≤2^w)
    (literal : dir.literal<2^w) (cells : task.cube.cells≤2^w) (stride : task.cube.cellStride≤2^w)
    (below : origin+3*task.cube.cables≤task.cube.header.header)
    (source : frame.source seen u=readings site.receipt.history.sharedInput)
    (decoded : (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) word.1),
      fun pair j => readCode (task.cube.header.cap+1) (word.2 pair j))=decl)
    (templateFit : LocalRow.templateLimit task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s<2^w)
    (team : bf.team=u.val)
    (cap : ∀ pair, load (cablePair (NativeDemands.cableOrder N cell edgeID) (crossSrc N cell) (crossDst N cell) lab)
      (crossWidth N cell ∘ (NativeDemands.cableOrder N cell edgeID).symm) pair ≤ task.cube.header.blocks*(task.cube.h*task.cube.b))
    (q : NativeAssignments.Routed (b:=task.cube.b) (s:=task.cube.s) who)
    (returned : frame.ReturnedOwnershipAt task seen ext template count q (PinStart.ownedVisits (ar:=task.cube) U active))
    (packetBits p d₁ J parameters expBits budget : ℕ)
    (box : Fin dir.entries → Fin task.cube.cells) (body : Fin dir.entries → BottomReports.BundleHeader)
    (Kpos : 1≤task.cube.K) (wpos : 0<w) (desc : 1≤dir.description)
    (ready : Ready (task.openInputs u.val head (tabs).ends site.control (tabs).livePairs
      (dir.teams*dir.sites) dir.entries packetBits box body) head (readings (v).owned.val.2.2) w)
    (reported : IssuedReportFrame task pub afterArg (tabs).ends site.control (list).length)
    {fragmentFit : (FragmentRows.Layout.fromFrame head (readings afterArg)).Fits w (readings afterArg)}
    {fragmentCells : task.fragments.cells=(FragmentRows.Layout.fromFrame head (readings afterArg)).cells}
    (emission : FragmentRows.SparseEmission task (FragmentRows.Layout.fromFrame head (readings afterArg)) afterArg fragmentFit fragmentCells)
    (bank : emission.output=(parts).1.val.2.2)
    (rate : ∀ pp' lp' (frameAddr axis : ℕ) (after : ℕ → ℕ), let geometry := LabelIndex.layout frameAddr after
      geometry.cells=task.cube.cells → geometry.cableCount=task.cube.cables →
      geometry.deliveryCount=(dir.directory pp' lp').length → geometry.labels=task.cube.alphabet →
      (CubeConstants.install task.id).slots+argumentDirectory task.cube.cells dir.entries+
        32*descriptorTicks geometry after (task.cube.alphabet-1) (task.cube.n+1)
          (weightLayout task.cube frameAddr axis) (teamLayout task.cube R)+
        (82*geometry.cableCount+cubeCoefficient task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s
          (Cube.Tally.argumentWidth task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s)*(task.cube.alphabet^2+X+1))+
        cellWork w (2^p+2^d₁) (J*(parameters*expBits)) X ≤ budget) :
    ∃ (z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac
        site.published.val.2.1 site.published.val.2.2) (assigned : ℕ → ℕ),
      let prof := powerHeaderImage task.cube bf.dst (readings z.val.2.2)
      CubeArena.DirectoryImage task.cube head site.control decl.1 R prof assigned (readings site.receipt.history.dataInput) ∧
      ∃ win : PinStart.PublishedArgumentWindow task task.id U (u:=u) (active u) decl lab recv width₀ X dir.description p d₁
        J parameters expBits (FragmentRows.Layout.fromFrame head (readings afterArg))
        (task.openInputs u.val head (tabs).ends site.control (tabs).livePairs (dir.teams*dir.sites) dir.entries packetBits box body).control
        (readings emission.output) budget, win.profile=prof ∧ win.assigned=assigned := by
  obtain ⟨placed,fit,⟨write⟩,raw,publishedAt,dataReady,records⟩ := PublishedPin.candidate_argument_publication task dir N cell
    edgeID portID original live a slotTeam slot packet origin gap bf hdr fields pub mac bitsAt postPin pinMem site
    aux siteID F x net ids wireFit bounds liveWidth image publication
  have headEq : head = a.frame := site.origin
  let windows : PreparationFrame.IssuedArgumentWindows (u:=u) (dir:=dir) (N:=N) (cell:=cell)
      (siteID:=siteID) (edgeID:=edgeID) (portID:=portID) (F:=F) (x:=x)
      (original:=original) (live:=live) (bounds:=bounds) (base:=a.next) (origin:=origin) (gap:=gap)
      (before:=site.geometry) (mid:=site.middle) (U:=U) (active:=active)
      (incoming:=pub) (runtime:=mac) (frame:=frame) (seen:=seen) (alphabet:=alphabet) :=
    PreparationFrame.ReturnedOwnershipAt.pinned_argument_window u dir N cell aux siteID edgeID portID F x
    net ids wireFit hk wordFit positive original live liveWidth bounds a.next origin gap site.geometry site.middle U active
    frame seen alphabet q returned
  obtain ⟨z,assigned,shape,directory,provide⟩ := @windows _ _ _ _ _ _ (by simpa only [headEq] using write)
    image (by simpa only [headEq] using placed) (by simpa only [headEq] using fit) header scratch originFit teams processors
    fieldCount literal cells stride below bf site.old site.fresh site.gates site.outputs site.width site.off site.ell site.control X
    site.profile site.claims site.pad word (by simpa only [headEq] using raw) decoded site.published.val.2.2
    (by simpa only [headEq] using publishedAt) _ _ _ _ site.receipt.history dataReady records source templateFit team cap
  have eqRows := NativeDemands.rows_eq_native N cell edgeID portID dir original live gap aux siteID F x a.frame
    origin (readings site.geometry) (readings site.middle) net ids wireFit bounds liveWidth image placed fit
  have rowCount : (list).length=(dir.directory pp lp).length := by
    exact congrArg List.length eqRows
  obtain ⟨fr,_,frRows,_,frCells,frCables,_⟩ := reported
  refine ⟨z,assigned,directory,?_⟩
  apply provide packetBits p d₁ J parameters expBits (CubeConstants.install task.id).slots box body Kpos wpos desc le_rfl ready fr
    frCables ((frRows.trans (rowCount.trans shape.2.2.1.symm)).le) ((frCells.symm.trans shape.1.symm).le)
    (readings emission.output) budget (congrArg readings bank)
  exact rate pp lp head decl.1.val _ shape.1 shape.2.1 shape.2.2.1 shape.2.2.2

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReindexedCandidateArgument.lean
section

/-! # The registered argument window on an equal planner layout -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing PackedHistoryCircuit
open BorderVNP.Cube Cube.Physical Cube.Scatter Cube.TeamRows Scatter.Assignment DiagonalTallyPacketEmit
open FiniteEvaluator Evaluator SignedPrep Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit
open Packing.Directory CellAddressPhysical Cube.MeanChoice Cube.LabelIndex Cube.NativeIntervals Cube.HostScatter
open TeamContraction.JointHeader CubeHeaderInstall LocalRow Physical.NativeAssignments
open Diagonal.ExternalSew.Fragments
open RoutingISA.Evaluator.ScheduleClock FiniteEvaluator.OpenSuffix DiagonalTallyCellReports CellMacro.Generator CellDispatch
open ProcessorSlots RoutingISA.CompactMachine
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 5500

variable {R r t pins₀ link inner e₀ w : ℕ} {Edge : Type} {G : Wiring R r t pins₀ link inner e₀ Edge}
variable {pin : Fin pins₀ → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable (u : Fin (R+1))
variable {D s n d k b : ℕ} {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
    {physical task : SignedTaskArena.Layout} (same : physical=task) (dir : Directory.Layout) (N : Network D P bits) (cell : N.Site → Fin physical.cube.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin physical.cube.cables) (portID : P ↪ Fin n)
    (F : Fields s physical.cube.cables n physical.cube.cells d k b σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (wordFit : b ≤ w) (positive : 0<physical.cube.cells)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ j,bits (live j)=dir.block) (bounds : dir.DestinationBounds)
    (origin gap : ℕ)

variable (U : Fin (R+1) → PinStart SparseExterior.driver e₀ w) (active : PinStart.JointPrefix task.id U)
variable {decl : LengthDeclaration task.cube.n task.cube.header.d} {template : DiagonalTallyPacketEmit.Frame}
    {count : ℕ} {common : List Bool} {publicAt : HeaderExterior L common → Fin (R+1) → Arg → Word w}
    {macroAt : HeaderExterior L common → Fin (R+1) → TeamOpcode.Macros w 8}
    {regAt : HeaderExterior L common → Fin (R+1) → Bank w}
    {memAt : HeaderExterior L common → Fin (R+1) → Memory w}
    (frame : PreparationFrame G L task.cube decl common pin publicAt macroAt regAt memAt)
    (seen : HeaderExterior L common) (alphabet : 0<physical.cube.header.d)

variable {X packetDim bankDim : ℕ} {word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    {owner : ℕ → Fin (R+1)} {group : Fin task.cube.header.d → Fin (R+1)} {guess : ℕ → Bool}
    (a : StartupArena) (slotTeam : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w packetDim)
    (bf : BroadcastFrame) (hdr : List Bool) (fields : Pins.ProcessorFields (a.operands slotTeam slot packet).layout)
    (bitsAt : Fin bankDim → Bool) {postPin : Bank w} {pinMem : Memory w}
    {sourcePub : Arg → Word w} {sourceMac : TeamOpcode.Macros w 8}
    {I A : Type} [Fintype I] {host : I → Fin task.cube.cells} {keys : I ↪ ℕ} {sizes : I → ℕ}
    {dest : A → Fin task.cube.cells} {amount : A → ℕ}
    (site : CandidateSite (X:=X) task.cube dir (NativeDemands.privatePair N cell edgeID portID dir original live gap)
      (NativeDemands.livePair N cell edgeID portID dir original live gap) word owner decl group a.frame a.next
      (a.operands slotTeam slot packet).layout fields bf guess sourcePub sourceMac
      postPin pinMem host keys sizes N (cast (congrArg (fun t : SignedTaskArena.Layout => N.Site → Fin t.cube.cells) same) cell) dest amount)

local_atom "pub" => (U u).pub
local_atom "head" => (pub 0).val
local_atom "mac" => CompactMachine.install SparseExterior.driver e₀ (U u).routines
local_atom "pr" => privateLayout head origin task.cube.cables task.cube.cells dir.entries dir.description gap
local_atom "tabs" => bases origin physical.cube.cables physical.cube.cells dir.entries
local_atom "pp" => ISA.placement (readings site.middle) (pr).raw
local_atom "lp" => ISA.placement (readings site.middle) (tabs).livePairs
local_atom "list" => NativeDemands.rows N cell edgeID portID dir original live gap
local_atom "recv" => NativeDemands.receiver N cell edgeID portID dir original live gap bounds
local_atom "width₀" => fun i : Fin (list).length => list[i.val].width
local_atom "physicalLab" => meanPackedLabel N cell recv width₀ (List.finRange physical.cube.cells)
  physical.cube.n physical.cube.header.d alphabet
local_atom "lab" => cast (congrArg (fun t : SignedTaskArena.Layout =>
  Fin t.cube.cells → Cube.Label (t.cube.n+1) t.cube.header.d) same) physicalLab
local_atom "actualRecv" => cast (congrArg (fun t : SignedTaskArena.Layout =>
  Fin (list).length → Fin t.cube.cells) same) recv
local_atom "who" => greedyOwner (blocks:=physical.cube.header.blocks) (K:=physical.cube.K) (h:=physical.cube.h) R physical.cube.b physical.cube.s physicalLab recv width₀
local_atom "v" => PinStart.visits task.id U (active u)
local_atom "afterArg" => (v).reports.val.2.2
local_atom "parts" => (argumentVisitsEquiv pub mac (v).reports.val.2.1 afterArg).symm (v).arguments

open RoutingISA.CompactMachine

include net ids wireFit hk wordFit positive liveWidth in
/-- Transport one complete issued window along equality of the planner and published
layouts. The native packet, raw placement arrays, and routed assignment stay in
their original numbering. The returned site uses its installed layout's cardinalities. -/
theorem PreparationFrame.ReturnedOwnershipAt.reindexed_candidate_argument
    (publication : PublishedPin task dir N
      (cast (congrArg (fun t : CubeArena.Layout => N.Site → Fin t.cells) (congrArg SignedTaskArena.Layout.cube same)) cell)
      (cast (congrArg (fun t : CubeArena.Layout => N.Edge ↪ Fin t.cables) (congrArg SignedTaskArena.Layout.cube same)) edgeID)
      portID original live a slotTeam slot packet origin gap bf hdr
      fields sourcePub sourceMac bitsAt postPin pinMem site.geometryRegs site.geometry site.used site.profileCost)
    (pubAt : sourcePub=pub) (macAt : sourceMac=mac)
    (image : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings site.geometry))
    (header : Header head origin task.cube.cables task.cube.cells dir.entries (readings site.geometry))
    (scratch : a.next+7*dir.candidates≤origin) (originFit : origin<2^w)
    (teams : dir.teams≤2^w) (processors : dir.processors≤2^w) (fieldCount : dir.fields≤2^w)
    (literal : dir.literal<2^w) (cells : task.cube.cells≤2^w) (stride : task.cube.cellStride≤2^w)
    (below : origin+3*task.cube.cables≤task.cube.header.header)
    (source : frame.source seen u=readings site.receipt.history.sharedInput)
    (decoded : (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) word.1),
      fun pair j => readCode (task.cube.header.cap+1) (word.2 pair j))=decl)
    (templateFit : LocalRow.templateLimit task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s<2^w)
    (team : bf.team=u.val)
    (cap : ∀ pair, load (cablePair (NativeDemands.cableOrder N cell edgeID) (crossSrc N cell) (crossDst N cell) physicalLab)
      (crossWidth N cell ∘ (NativeDemands.cableOrder N cell edgeID).symm) pair ≤ physical.cube.header.blocks*(physical.cube.h*physical.cube.b))
    {routeOwner : (Cube.Packet task.cube.n task.cube.header.d task.cube.header.blocks →
      Cube.Selector task.cube.n task.cube.K task.cube.h) → Fin task.cube.header.d → Fin (R+1)}
    (ownerCoordinates : HEq routeOwner who)
    (q : NativeAssignments.Routed (b:=task.cube.b) (s:=task.cube.s) routeOwner)
    (returned : frame.ReturnedOwnershipAt task seen ext template count q (PinStart.ownedVisits (ar:=task.cube) U active))
    (control : ℕ) (controlAt : site.control=control)
    (packetBits p d₁ J parameters expBits budget : ℕ)
    (box : Fin dir.entries → Fin task.cube.cells) (body : Fin dir.entries → BottomReports.BundleHeader)
    (Kpos : 1≤task.cube.K) (wpos : 0<w) (desc : 1≤dir.description)
    (ready : Ready (task.openInputs u.val head (tabs).ends control (tabs).livePairs
      (dir.teams*dir.sites) dir.entries packetBits box body) head (readings (v).owned.val.2.2) w)
    (reported : IssuedReportFrame task pub afterArg (tabs).ends control (list).length)
    {fragmentFit : (FragmentRows.Layout.fromFrame head (readings afterArg)).Fits w (readings afterArg)}
    {fragmentCells : task.fragments.cells=(FragmentRows.Layout.fromFrame head (readings afterArg)).cells}
    (emission : FragmentRows.SparseEmission task (FragmentRows.Layout.fromFrame head (readings afterArg)) afterArg fragmentFit fragmentCells)
    (bank : emission.output=(parts).1.val.2.2)
    (rate : ∀ pp' lp' (frameAddr axis : ℕ) (after : ℕ → ℕ), let geometry := LabelIndex.layout frameAddr after
      geometry.cells=task.cube.cells → geometry.cableCount=task.cube.cables →
      geometry.deliveryCount=(dir.directory pp' lp').length → geometry.labels=task.cube.alphabet →
      (CubeConstants.install task.id).slots+argumentDirectory task.cube.cells dir.entries+
        32*descriptorTicks geometry after (task.cube.alphabet-1) (task.cube.n+1)
          (weightLayout task.cube frameAddr axis) (teamLayout task.cube R)+
        (82*geometry.cableCount+cubeCoefficient task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s
          (Cube.Tally.argumentWidth task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s)*(task.cube.alphabet^2+X+1))+
        cellWork w (2^p+2^d₁) (J*(parameters*expBits)) X ≤ budget) :
    ∃ (z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac
        site.published.val.2.1 site.published.val.2.2) (assigned : ℕ → ℕ),
      let prof := powerHeaderImage task.cube bf.dst (readings z.val.2.2)
      CubeArena.DirectoryImage task.cube head control decl.1 R prof assigned (readings site.receipt.history.dataInput) ∧
      ∃ win : PinStart.PublishedArgumentWindow task task.id U (u:=u) (active u) decl lab actualRecv width₀ X dir.description p d₁
        J parameters expBits (FragmentRows.Layout.fromFrame head (readings afterArg))
        (task.openInputs u.val head (tabs).ends control (tabs).livePairs (dir.teams*dir.sites) dir.entries packetBits box body).control
        (readings emission.output) budget, win.profile=prof ∧ win.assigned=assigned := by
  subst control
  subst sourcePub
  subst sourceMac
  subst task
  have ownerEq := eq_of_heq ownerCoordinates
  subst routeOwner
  exact PreparationFrame.ReturnedOwnershipAt.candidate_issued_argument u dir N cell aux siteID edgeID portID F x
    net ids wireFit hk wordFit positive original live liveWidth bounds origin gap U active frame seen alphabet
    a slotTeam slot packet bf hdr fields bitsAt site publication image header scratch originFit teams processors
    fieldCount literal cells stride below source decoded templateFit team cap q returned packetBits p d₁ J parameters expBits
    budget box body Kpos wpos desc ready reported emission bank rate

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCandidateOwnedReadback.lean
section

/-! # The owned lookup and copied subtotal from the candidate's actual signed publisher -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace TeamContraction

open private runAt from OAI.Computability.BorderVNP.DiagonalSignedReceivedSupplyRoom
open PackedHistoryCircuit
open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Scatter Scatter.Assignment SignedPrep TeamRows Tally
open DiagonalTallyPacketEmit CellMacro.Generator JointHeader ProcessorSlots SignedTaskArena FiniteEvaluator
set_option maxHeartbeats 1500000
set_option maxRecDepth 7500

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} (sa : SignedTaskArena.Layout) {decl : LengthDeclaration sa.cube.n sa.cube.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w}
    {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks →
      Selector sa.cube.n sa.cube.K sa.cube.h) → Fin sa.cube.header.d → Fin (R+1)}
    (S : SourceReports sa.cube owners) (F : PreparationFrame G L sa.cube decl header pin pub mac reg mem)
    (B : F.Builders fixed sa.id owners) (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared sa.cube owners decl // S.pins v.val}) (reports : S.actual q.val.val)

local_atom "full" => (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩
local_atom "raw" => declaredWords sa.cube owners decl q.val
local_atom "z" => F.replay fixed raw
local_atom "physical" => (B raw).owned.symm ⟨q.val.val,q.val.property,rfl⟩
local_atom "family" => ownedHistory sa.cube (pub z.1) (mac z.1)
  (fun u => ((B raw).constants u).val.2.1) (fun u => ((B raw).constants u).val.2.2) physical
local_atom "visited" => fun u =>
  (visitsEquiv sa.id (pub full.1 u) (mac full.1 u) (reg full.1 u) (mem full.1 u)).symm (full.2 u)

local_atom "data" => bankData q.val.val.2 sa.cube.header.packetBase sa.cube.singleBank
local_atom "numbering" => Fin.valEmbedding ∘ owners q.val.val.1

variable (publication : F.LookupPublication sa) (template : Frame)
local_atom "entries" =>
  (publication.directory.directory publication.privatePlacement publication.livePlacement).length
local_atom "slots" => entries+sa.cube.header.d.choose 2
local_atom "pack" =>
  CubeConstants.inArena template sa.cube.stop sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s
local_atom "ids" =>
  CubeConstants.idBase sa.cube.stop sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s

open PackedHistoryCircuit LocalRow Crossing

include template in
/-- The recovered shared transmission installs the lookup deck and preserves the
subtotal of the chosen candidate on its very same owned return. All private
report guesses use the one public candidate writer and the original signed
packet. -/
theorem PreparationFrame.sourceEquiv_candidateOwnedReadback
    {X : ℕ} {D₀ : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {word : Broadcast sa.cube.n sa.cube.header.d sa.cube.header.cap} {representative : ℕ → Fin (R+1)}
    {group₀ : Fin sa.cube.header.d → Fin (R+1)} {base₀ receiving : ℕ} {pins₀ : Pins.Layout}
    {fields₀ : Pins.ProcessorFields pins₀} {copy : BroadcastFrame} {guess : ℕ → Bool}
    {I : Type*} [Fintype I] {host : I → Fin sa.cube.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {depth : ℕ} {P A : Type*} {bits : P → ℕ} {N : Crossing.Network depth P bits} {cell : N.Site → Fin sa.cube.cells}
    {recv : A → Fin sa.cube.cells} {amount : A → ℕ} (u : Fin (R+1))
    (candidate : CandidateSite (X:=X) sa.cube D₀ pp lp word representative decl group₀ base₀ receiving
      pins₀ fields₀ copy guess (pub z.1 u) (mac z.1 u) (reg z.1 u) (mem z.1 u) host key sizes N cell recv amount)
    (sourceRAM : F.source z.1 u=readings candidate.receipt.history.sharedInput)
    (A₀ : StartupArena) {res side blocks cap hdrWidth : ℕ}
    (packet : PositiveFields res side blocks cap sa.cube.teams sa.dim hdrWidth) (previous : Fin 81 → Word w)
    (origin : ℕ)
    (signed : candidate.old=routingExtension (sa.extension (rawAddress A₀ res side blocks cap) u.val hdrWidth previous)
      D₀ origin sa.cube.cables sa.cube.cells)
    (bitsRead : padded (spelling (candidate.profile++DeclarationBits.spelling word) candidate.claims)
      candidate.pad=packet.bits)
    (head : (pub z.1 u 0).val=A₀.frame) (dest : copy.dst=A₀.broadcastBase)
    (size : A₀.header=PositiveFields.width res side blocks cap sa.cube.teams sa.dim hdrWidth)
    (secondary : A₀.next ≤ sa.cube.header.header) {query guesses gates : ℕ}
    (endFit : sa.endAddress w query guesses gates<2^w) (teamCount : sa.cube.teams=R+1)
    (teamsFit : sa.cube.teams<2^w) (widthFit : hdrWidth≤w) (wordPos : 0<w)
    (common : ∀ v,readings (pub z.1 v) 0=publication.frame)
    (room : sa.after.packed ≤ 2^w) (values : CubeConstants.valueBound sa.id<2^w)
    (replayRoom : sa.cube.ReplayRoom w publication.frame)
    (words : ∀ v : Fin (R+1), SharedCubeWords sa decl F.group v.val (readings (pub z.1 v)) (F.source z.1 v) entries)
    (scheduled : F.group=owners q.val.val.1) (demand : ℕ)
    (capacity : (CubeVisits.teamList (data).axis sa.cube.header.blocks numbering u.val).length ≤ sa.p.report.vertices)
    (digitsFit : Tally.argumentWidth sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s ≤ sa.p.report.cubeWidth) :
    (pub full.1 u 0).val=A₀.frame ∧
      CubePacket.WordPrepared (gadgetLookup sa (pub full.1 u) numbering u.val demand data)
        sa.id (pub full.1 u) (visited u).owned.val.2.2 ∧
      HeaderSeed sa packet (pub full.1 u) (rawAddress A₀ res side blocks cap) u.val (visited u).owned.val.2.2 := by
  obtain ⟨H,f,writer,rows,handoff⟩ := publication.replayedOwnership sa fixed S F B q template common room values
    replayRoom (fun v => (words v).scanner) (fun v => (words v).fields template)
  have receipt := F.replay_observed_owned sa fixed S B q template slots f writer rows handoff scheduled
  have seed := candidate.sharedHeaderSeed sa A₀ packet previous origin u.val signed bitsRead head dest size secondary
    endFit teamsFit (by rw [teamCount]; exact u.isLt) widthFit wordPos
  have copied := writer.returned_header_seed sa A₀ packet (F.frame z.1) handoff receipt u
    candidate.receipt.history.sharedInput head size secondary seed (fun j _ => congrFun sourceRAM j)
  have deck := writer.returned_gadget_lookup sa (F.frame z.1) handoff receipt u demand ((words u).lookup _)
    room capacity digitsFit
  let ok (fam : TeamRows.Returns (Fin (R+1)) sa.cube w) :=
    (fam.pub u 0).val=A₀.frame ∧ CubePacket.WordPrepared (gadgetLookup sa (fam.pub u) numbering u.val demand data)
      sa.id (fam.pub u) (fam.output u) ∧ HeaderSeed sa packet (fam.pub u)
      (rawAddress A₀ res side blocks cap) u.val (fam.output u)
  exact (congrArg ok (F.sourceEquiv_owned_history fixed S B agree q reports)).mpr ⟨head,deck,copied⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedSiteOwnedReadback.lean
section

/-! # Native lookup and header at the calendar's attained signed sites -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Evaluator RoutingISA.Transmission RoutingISA.Evaluator.SignedPrep
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment JointHeader PackedHistoryCircuit LocalRow Crossing
open DiagonalTallyPacketEmit FiniteEvaluator
open scoped BigOperators

variable {R r t d link inner n w volume : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (skeleton : WireLayout (R+1) r link) (header : List Bool) (task : SignedTaskArena.Layout)
    (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)
    (frame receivingBase : ℕ) (owner : ℕ → Fin (R+1)) (word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
    (pub : HeaderExterior skeleton header → Fin (R+1) → Arg → Word w)
    (mac : HeaderExterior skeleton header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior skeleton header → Fin (R+1) → Bank w) (mem : HeaderExterior skeleton header → Fin (R+1) → Memory w)
    {I : Type*} [Fintype I] (host : I → Fin task.cube.cells) (key : I ↪ ℕ) (sizes : I → ℕ)
    {dim : ℕ} {P A : Type*} {bits : P → ℕ} [Fintype A] (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells)
    (label : Fin task.cube.cells → Label (task.cube.n+1) task.cube.header.d) (recv : A → Fin task.cube.cells) (amount : A → ℕ)

set_option quotPrecheck false
local_atom "ar" => task.cube
local_atom "decl" => Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) word.1))
  (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (word.2 p j))
local_atom "grp" => declaredTeam ar decl label recv amount R
local_atom "own" => greedyOwner R task.cube.b task.cube.s label recv amount
local_atom "count" => (D.directory pp lp).length
local_atom "total" => count+task.cube.header.d.choose 2
local_atom "X" => HeaderExterior skeleton header
local notation3 (prettyPrint := false) "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation3 (prettyPrint := false) "BF" u => G.transferFrame u skeleton.header (dst u)

variable (wire : WireLayout (R+1) r link) (same : wire.header=skeleton.header)
local_atom "back" => (HeaderExterior.changeLayout skeleton wire same header).symm


set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

local notation3 (prettyPrint := false) "atSite(" x "," u ")" => CandidateSite («X»:=volume) ar D pp lp word owner decl grp frame receivingBase
    (PL u) (G.processorFields u pin (Subtype.val x) (ib u) (hb u) (sb u)) (BF u) (guess u) (pub x u) (mac x u)
    (reg x u) (mem x u) host key sizes N cell recv amount

open RoutingISA.SignedTaskArena Physical.NativeLedger RoutingISA.Evaluator.SignedPrep
open DiagonalTallyCellReports

variable {res : ℕ} (arena : ProcessorSlots.StartupArena)
    (packet : PositiveFields res task.cube.n task.cube.header.d task.cube.header.cap task.cube.teams task.dim w)
    (previous : Fin 81 → VPVNP.BurstRAM.Word w) (origin fresh gates outputs field off ell ctl : ℕ)
    (fixed : Routing.Block (R+1))
    (source : SourceReports task.cube (greedyOwner R task.cube.b task.cube.s label recv amount))
    (F : PreparationFrame G wire task.cube (Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) word.1)) (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (word.2 p j))) header pin (pub ∘ (HeaderExterior.changeLayout skeleton wire same header).symm) (mac ∘ (HeaderExterior.changeLayout skeleton wire same header).symm) (reg ∘ (HeaderExterior.changeLayout skeleton wire same header).symm) (mem ∘ (HeaderExterior.changeLayout skeleton wire same header).symm))
    (B : F.Builders fixed task.id (greedyOwner R task.cube.b task.cube.s label recv amount)) (agree : F.SourceAgreement fixed source B)
    (q : {v : Declared task.cube (greedyOwner R task.cube.b task.cube.s label recv amount) (Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) word.1)) (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (word.2 p j))) // source.pins v.val}) (reports : source.actual q.val.val)

local_atom "rawBase" => rawAddress arena res task.cube.n task.cube.header.d task.cube.header.cap
local notation3 (prettyPrint := false) "old(" u ")" => routingExtension (task.extension rawBase (Fin.val u) w previous)
  D origin task.cube.cables task.cube.cells
local_atom "payload" => declaredWords ar own decl q.val
local_atom "replayed" => F.replay fixed payload
local_atom "full" => (F.sourceEquiv fixed source B agree).symm ⟨q,reports⟩
local notation3 (prettyPrint := false) "visited" u => (visitsEquiv task.id ((pub ∘ back) full.1 u)
  ((mac ∘ back) full.1 u) ((reg ∘ back) full.1 u) ((mem ∘ back) full.1 u)).symm (full.2 u)
local_atom "banks" => bankData q.val.val.2 task.cube.header.packetBase task.cube.singleBank
local_atom "numbers" => Fin.valEmbedding ∘ own q.val.val.1

/-- On the actually attained signed site, decode the raw copied header and the native
lookup without introducing a separate execution of the geometry interpreter. The
extra observations on the returned trace can include its 37 signed control fields. -/
theorem PreparationFrame.SelectedLookupSites.signedOwnedReadback
    {Trace : HeaderExterior skeleton header → Fin (R+1) → Type}
    (state : ∀ x u, Trace x u → RoutingISA.Bank w × VPVNP.BurstRAM.Memory w)
    (charge : ∀ x u, Trace x u → ℕ × ℕ)
    (tail : ∀ (x : HeaderExterior skeleton header) (u : Fin (R+1)), atSite(x,u) → Trace x u → Prop)
    (chosen : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase
      owner word pub mac reg mem host key sizes N cell label recv amount wire same (fun x u site =>
        ∃ trace : Trace x u,
          site.OnReturn old(u) fresh gates outputs field off ell ctl (List.ofFn packet.profile)
              (DiagonalTallyRAM.broadcast w packet.rawCounts) 0 (state x u trace).1 (state x u trace).2
              (charge x u trace).1 (charge x u trace).2 ∧ tail x u site trace))
    (cube : word=packet.cube) (valid : declarationInRange word) (axes : task.cube.header.a=task.cube.n+1)
    (base : frame=arena.frame) (size : arena.header=PositiveFields.width res task.cube.n task.cube.header.d
      task.cube.header.cap task.cube.teams task.dim w)
    (secondary : arena.next ≤ task.cube.header.header) {query guesses reader : ℕ}
    (endFit : task.endAddress w query guesses reader<2^w) (space : task.after.packed≤2^w)
    (teamCount : task.cube.teams=R+1) (teamsFit : task.cube.teams<2^w) (wordPos : 0<w)
    (values : CubeConstants.valueBound task.id<2^w) (room : task.cube.ReplayRoom w frame)
    (u : Fin (R+1)) (destination : dst u=arena.broadcastBase)
    (demand : ℕ)
    (capacity : (CubeVisits.teamList (banks).axis task.cube.header.blocks numbers u.val).length≤task.p.report.vertices)
    (digits : Tally.argumentWidth task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s≤task.p.report.cubeWidth) :
    (((pub ∘ back) full.1 u) 0).val=arena.frame ∧
      CubePacket.WordPrepared (gadgetLookup task ((pub ∘ back) full.1 u) numbers u.val demand banks)
        task.id ((pub ∘ back) full.1 u) (visited u).owned.val.2.2 ∧
      HeaderSeed task packet ((pub ∘ back) full.1 u) rawBase u.val (visited u).owned.val.2.2 := by
  let x := back (replayed).1
  let candidate := chosen.site x u
  obtain ⟨r,attained,_⟩ := chosen.attained x u
  have headerRead : padded (spelling (candidate.profile++DeclarationBits.spelling word) candidate.claims)
      candidate.pad=packet.bits := by
    rw [show candidate.profile=List.ofFn packet.profile from attained.copiedProfile,
      show candidate.claims=DiagonalTallyRAM.broadcast w packet.rawCounts from attained.copiedClaims,
      show candidate.pad=0 from attained.padding,cube]
    exact packet.bits_eq_emitted.symm
  have fields := chosen.sharedCubeWords (fun y j => by
    obtain ⟨r,assigned,_⟩ := chosen.attained y j
    exact ⟨previous,origin,task.cube.cables,task.cube.cells,rawBase,w,assigned.oldWords⟩) valid axes space
  have groups := F.groupMap ar label recv amount chosen.projection.groupNumber q.val
  exact F.sourceEquiv_candidateOwnedReadback task fixed source B agree q reports chosen.publication (task.lookupFrame 0)
    u candidate (chosen.projection.image (replayed).1 u) arena packet previous origin attained.oldWords headerRead
    (candidate.origin.trans base) destination size secondary endFit teamCount teamsFit le_rfl wordPos
    (chosen.commonFrame (replayed).1) space values room (fields (replayed).1) groups demand capacity digits

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedHostFrame.lean
section

/-! # The same native candidate specification on an independently selected frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Evaluator RoutingISA.Transmission RoutingISA.Evaluator.SignedPrep
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment JointHeader PackedHistoryCircuit LocalRow Crossing
open DiagonalTallyPacketEmit FiniteEvaluator
open scoped BigOperators

variable {R r t d link inner n w volume : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (skeleton : WireLayout (R+1) r link) (header : List Bool) (task : SignedTaskArena.Layout)
    (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)
    (frame receivingBase : ℕ) (owner : ℕ → Fin (R+1)) (word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
    (pub : HeaderExterior skeleton header → Fin (R+1) → Arg → Word w)
    (mac : HeaderExterior skeleton header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior skeleton header → Fin (R+1) → Bank w) (mem : HeaderExterior skeleton header → Fin (R+1) → Memory w)
    {I : Type*} [Fintype I] (host : I → Fin task.cube.cells) (key : I ↪ ℕ) (sizes : I → ℕ)
    {dim : ℕ} {P A : Type*} {bits : P → ℕ} [Fintype A] (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells)
    (label : Fin task.cube.cells → Label (task.cube.n+1) task.cube.header.d) (recv : A → Fin task.cube.cells) (amount : A → ℕ)

set_option quotPrecheck false
local_atom "ar" => task.cube
local_atom "decl" => Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) word.1))
  (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (word.2 p j))
local_atom "grp" => declaredTeam ar decl label recv amount R
local_atom "own" => greedyOwner R task.cube.b task.cube.s label recv amount
local_atom "count" => (D.directory pp lp).length
local_atom "total" => count+task.cube.header.d.choose 2
local_atom "X" => HeaderExterior skeleton header
local notation3 (prettyPrint := false) "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation3 (prettyPrint := false) "BF" u => G.transferFrame u skeleton.header (dst u)

variable (wire : WireLayout (R+1) r link) (same : wire.header=skeleton.header)
local_atom "back" => (HeaderExterior.changeLayout skeleton wire same header).symm


set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

local notation3 (prettyPrint := false) "atSite(" x "," u ")" => CandidateSite («X»:=volume) ar D pp lp word owner decl grp frame receivingBase
    (PL u) (G.processorFields u pin (Subtype.val x) (ib u) (hb u) (sb u)) (BF u) (guess u) (pub x u) (mac x u)
    (reg x u) (mem x u) host key sizes N cell recv amount
variable {G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
  pub mac reg mem host key sizes N cell label recv amount wire same}
/-- The concrete site and header types at any other legal routing of this header. -/
abbrev PreparationFrame.SelectedLookupSites.FrameAt
    {F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back)}
    {evidence : ∀ (x : HeaderExterior skeleton header) (u : Fin (R+1)), atSite(x,u) → Prop}
    (_prototype : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
      pub mac reg mem host key sizes N cell label recv amount wire same evidence)
    (route : WireLayout (R+1) r link) (aligned : route.header=skeleton.header) :=
  let pull := (HeaderExterior.changeLayout skeleton route aligned header).symm
  PreparationFrame G route ar decl header pin (pub ∘ pull) (mac ∘ pull) (reg ∘ pull) (mem ∘ pull)

/-- Retain the same native tables and per-site evidence while independently
quantifying over the complete frame and the selected sites. -/
abbrev PreparationFrame.SelectedLookupSites.SitesAt
    {F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back)}
    {evidence : ∀ (x : HeaderExterior skeleton header) (u : Fin (R+1)), atSite(x,u) → Prop}
    (prototype : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
      pub mac reg mem host key sizes N cell label recv amount wire same evidence)
    (route : WireLayout (R+1) r link) (aligned : route.header=skeleton.header)
    (selectedFrame : prototype.FrameAt route aligned) :=
  selectedFrame.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
    pub mac reg mem host key sizes N cell label recv amount route aligned evidence

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCandidateControlTests.lean
section

/-! # The control return equation on the actual signed candidate writers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube Physical Scatter TeamRows DiagonalTallyPacketEmit FiniteEvaluator Evaluator
open BorderVNP.Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open NativeIntervals HostAddress VPVNP.MotifBase Diagonal.ExternalSew
open BottomReports BundleSort Diagonal.ExternalSew.FieldExport

open MeanChoice LabelIndex RoutingOutputs.NativeDemands LocalRow CubeHeaderInstall
open PackedHistoryCircuit Evaluator.SignedPrep Cube.HostScatter
open scoped Classical

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    (task : SignedTaskArena.Layout)
    {group : Fin task.cube.header.d → Fin (R+1)}
    {F : TeamRows.Returns (Fin (R+1)) task.cube w}
    {owners : (Packet task.cube.n task.cube.header.d task.cube.header.blocks → Selector task.cube.n task.cube.K task.cube.h) →
      Fin task.cube.header.d → Fin (R+1)}
    {template : Frame} {id : TableEntry task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s → ℕ} {count : ℕ}


variable {dim sites ports cellBits lenBits geometryBits geoOrigin next gap bankBits broadcast frame X : ℕ}
    {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ} (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin ports)
    (fields : Fields sites task.cube.cables ports task.cube.cells cellBits lenBits geometryBits σ)
    (x : Fin (R+1) → σ → Bool) (original : Fin D.entries ↪ N.Site) (live : (Fin D.teams × Fin D.sites) ↪ P)
    (bounds : D.DestinationBounds) (shape : Fin D.entries → BottomReports.BundleSort.Shape)
    (valid : VPVNP.VerifierNetwork.Frame σ Unit) (raw : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
    (hd : 0<task.cube.header.d)
local_atom "ar" => task.cube
local_atom "decl" => Prod.mk (Fin.ofNat ((ar).n+1) (readCode ((ar).n+1) raw.1))
  (fun (p : Sym2 (Fin (ar).header.d)) (j : Fin ((ar).n+1)) => readCode ((ar).header.cap+1) (raw.2 p j))
local_atom "ls" => NativeDemands.rows N cell edgeID portID D original live gap
local_atom "receiver" => NativeDemands.receiver N cell edgeID portID D original live gap bounds
local_atom "widths" => fun i : Fin (ls).length => (ls)[i.val].width
local_atom "labels" => meanPackedLabel N cell receiver widths (List.finRange (ar).cells) (ar).n (ar).header.d hd
local_atom "ord" => NativeDemands.cableOrder N cell edgeID
local_atom "tables" => bases geoOrigin (ar).cables (ar).cells D.entries
local_atom "ctrl" => controlsBase geoOrigin (ar).cables (ar).cells D.entries (D.teams*D.sites)
local_atom "pr" => privateLayout frame geoOrigin (ar).cables (ar).cells D.entries D.description gap
local_atom "il" => signedChooserLayout (ar) frame geoOrigin
local_atom "banks" => (ar).cellWriter frame ctrl (decl).1
local_atom "headers" => geometryHeaders fields (siteID ∘ original) D.description (bankConfig banks gap valid) shape
local_atom "oldPtrs" => siteID ∘ original
local_atom "livePtrs" => portID ∘ live ∘ finProdFinEquiv.symm

variable {I : Type} [Fintype I] {host : I → Fin task.cube.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {F₀ : (u : Fin (R+1)) → Pins.ProcessorFields (pins u)} (bf : Fin (R+1) → BroadcastFrame)
    {guess : Fin (R+1) → ℕ → Bool} {reg : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}
    (site : ∀ u, CandidateSite (X:=X) task.cube D pp lp raw owner
       (Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) raw.1))
         (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (raw.2 p j))) group frame next (pins u) (F₀ u) (bf u) (guess u)
      (H u).pub (H u).macros (reg u) (mem u) host key sizes N cell (NativeDemands.receiver N cell edgeID portID D original live gap bounds)
        (fun i : Fin (NativeDemands.rows N cell edgeID portID D original live gap).length =>
            (NativeDemands.rows N cell edgeID portID D original live gap)[i.val].width))
local notation3 (prettyPrint := false) "W(" u ")" => (site u).receipt.history
local notation3 (prettyPrint := false) "before(" u ")" => (site u).geometry
local notation3 (prettyPrint := false) "mid(" u ")" => (site u).middle
local notation3 (prettyPrint := false) "published(" u ")" => (site u).published.val.2.2
local notation3 (prettyPrint := false) "dir(" u ")" => readings (site u).receipt.labeling.val.2.2
local notation3 (prettyPrint := false) "rawP(" u ")" => Directory.ISA.placement (readings (mid(u))) (pr).raw
local notation3 (prettyPrint := false) "liveP(" u ")" => Directory.ISA.placement (readings (mid(u))) (tables).livePairs
local notation3 (prettyPrint := false) "hdr(" u ")" => fun i : Fin D.entries =>
  geometryHeader (Retains.id N) siteID fields (x:=x u) pr (readings (W(u)).dataInput) (ar).hostDirectory original i
    (shape i).copies (shape i).fine (shape i).incoming (shape i).cap

local_atom "reported" => fun j : Fin D.entries => (shape j).header
  ((ar).cellBank+(cell (original j)).val*(ar).cellStride+
    (NativeDemands.destination N cell edgeID portID D original live gap (.inl j)).2)
  (siteBase N cell (cell (original j)) siteID aux ⟨original j,rfl⟩)

set_option maxRecDepth 8000
set_option maxHeartbeats 3500000

/-- The joint owned return on the true per-team candidate site has exactly
the padding test of the frozen packet. Its actual pre-interval memory is
recovered from the executed chooser rather than chosen as an extra column. -/
theorem SharedWriters.candidate_control_tests (writer : SharedWriters f g src)
    (q : NativeAssignments.Routed (b:=(ar).b) (s:=(ar).s) owners)
    (symbols : SymbolFrame g (src anchor) (ar).header.blocks (ar).K (ar).h decl group)
    (handoff : OwnedHandoff f g src (ar) decl group template id count F)
    (receipt : ObservedOwned (ar) decl group F owners (f.receivedRows g group) q)
    (common : D.directory pp lp=ls) (shared : ∀ u,src u=readings (W(u)).sharedInput)
    (old : Fin (R+1) → Fin 81 → Word w) (pinned subtotal : ℕ)
    (literal : ∀ u,(site u).old = routingExtension (task.extension pinned (bf u).team subtotal (old u))
      D geoOrigin (ar).cables (ar).cells)
    (address : ∀ u,(site u).control=ctrl) (copyAt : ∀ u,(bf u).dst=broadcast)
    (net : ∀ u, Represents N cell aux siteID edgeID portID fields (x u)) (codes : ∀ c,(fields.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^geometryBits)
    (hk : lenBits≤geometryBits) (wordFit : geometryBits≤w) (positive : 0<(ar).cells)
    (liveWidth : ∀ j, bits (live j)=D.block)
    (img : ∀ u, Image fields oldPtrs livePtrs (x u) geoOrigin (readings (before(u))))
    (placement : ∀ u,(pr).Image (readings (before(u))) D.entries (readings (mid(u))))
    (privateRoom : ∀ u,(pr).Fits w (readings (before(u))))
    (head : ∀ u, Header frame geoOrigin (ar).cables (ar).cells D.entries (readings (before(u))))
    (nativeW : ∀ u, Nonempty (SlottedWriter (ar) D (rawP(u)) (liveP(u)) (pins u) (H u).pub (mid(u)) next host key sizes))
    (scratch : next+7*D.candidates≤geoOrigin) (originFit : geoOrigin<2^w)
    (teams : D.teams≤2^w) (procs : D.processors≤2^w) (fieldFit : D.fields≤2^w) (lit : D.literal<2^w)
    (cells : (ar).cells≤2^w) (strideFit : (ar).cellStride≤2^w)
    (room : task.OpenRoom frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries (2^bankBits) w)
    (payload : ctrl ≤ task.p.bundlePayload) (rank : task.p.bundleInverse=task.p.bundlePayload+2^bankBits)
    (ctrlFit : ∀ i : Fin 37,task.controls i.val < 2^geometryBits)
    (boot : ∀ u, task.OpenFields u.val frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries
      (readings (before(u))))
    (keysFit : (ar).cells < 2^lenBits) (descFit : D.description < 2^geometryBits)
    (scanFit : 2^Nat.clog 2 D.entries*D.description < 2^geometryBits)
    (copies : ∀ i,(shape i).copies < 2^geometryBits)
    (strides : ∀ i,bottomStride ((shape i).fine+(shape i).incoming) (shape i).cap < 2^geometryBits)
    (capacity : ∀ c,suppliedSize N cell c+gap+Directory.DataSlabs.size (cell ∘ original) (fun _ => D.description) c ≤ (ar).cellStride)
    (controls : ∀ u (i : Fin 37),readings (before(u)) (ctrl+i.val)=task.controls i.val)
    (sorted : ∀ u (j : Fin (2^bankBits+2^bankBits)),readings (before(u)) (task.p.bundlePayload+j.val)=
      ParseBatchSort.value (fun v => (CellPacketGeometry.geometry (source (ar).cells bankBits headers)).eval (x u) (.inl (j,v))))
    (packing : ∀ v,load (cablePair ord (crossSrc N cell) (crossDst N cell) labels)
      (crossWidth N cell ∘ (ord).symm) v ≤ (ar).header.blocks*((ar).h*(ar).b)) :
    let prog := fun u : Fin (R+1) => task.openInputs u.val frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites)
      D.entries bankBits (cell ∘ original) reported
    OpenSuffix.ControlFamily prog F.pub F.macros F.finalRegs F.output
      (NativeAssignments.RoutedPins N cell owners (packedSlotEmbedding N cell ord labels (ar).header.blocks ((ar).h*(ar).b) packing) q) ∧
    ∀ u,FrozenControlReadback task (prog u) u.val frame (F.pub u 0).val ctrl (tables).ends (tables).livePairs
      (D.teams*D.sites) D.entries (D.directory pp lp).length w (fun c => suppliedSize N cell c)
      (readings (W(u)).dataInput) (readings (F.output u)) := by
  let mid := fun u => (site u).middle
  let before := fun u => (site u).geometry
  have below : geoOrigin+3*(ar).cables≤(ar).header.header := by
    have bound := room.controlEnd
    dsimp only [controlsBase,bases] at bound
    omega
  have scan (u : Fin (R+1)) :
      ∃ m : Memory w, (il).Image (readings m) (il).count (dir(u)) ∧ (il).Fits w (readings m) ∧
      (il).Fields (readings m) ∧ CableColumns (ar) frame il (readings m) ∧
      (∀ z<(ar).publicBase, dir(u) z=readings (published(u)) z) ∧
      ∃ row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin (ar).cables,
        (∀ e,row (ord e)=edgeID e.val) ∧ PhysicalRows N cell il (readings m) ord row Fin.valEmbedding labels
          (productCode (ar).n (ar).header.d (ar).alphabet rfl) := by
    have frameAt := (site u).origin
    have start := candidate_interval_rows (ar) D N cell aux siteID edgeID portID fields (x u) (net u) codes fieldRoom
      hk wordFit positive original live liveWidth bounds (H u).pub next geoOrigin gap raw (site u) common
      (by simpa only [frameAt] using (nativeW u).some) (img u) (by simpa only [frameAt] using placement u)
      (by simpa only [frameAt] using privateRoom u) (by simpa only [frameAt] using head u) scratch originFit teams procs fieldFit lit cells strideFit below
    obtain ⟨m,im,fit,fields₀,space,lower,row,aligned,physical⟩ := start
    let exactRows (h : ℕ) := PhysicalRows N cell (signedChooserLayout (ar) h geoOrigin) (readings m) ord row
      Fin.valEmbedding labels (productCode (ar).n (ar).header.d (ar).alphabet rfl)
    exact ⟨m,by simpa only [frameAt] using im,by simpa only [frameAt] using fit,by simpa only [frameAt] using fields₀,
      by simpa only [frameAt] using space,lower,row,aligned,Eq.mp (congrArg exactRows frameAt) physical⟩
  choose prev im fits phys space low row aligned rows using scan
  have entered (u : Fin (R+1)) : published(u)=Directory.ISA.publish (mid u) frame next (D.directory pp lp) := by
    simpa only [(site u).origin] using (site u).actual
  have native (u : Fin (R+1)) : NativeEntry (ar) frame ctrl (decl).1 R
      (powerHeaderImage (ar) broadcast (dir(u))) (readings (Directory.ISA.publish (mid u) frame next (D.directory pp lp)))
      (readings (W(u)).dataInput) := by
    have input := (site u).input
    rw [literal u] at input
    have out := (site u).receipt.native_entry task (site u).placement (bf u) (old u) geoOrigin (ar).cables (ar).cells
      pinned subtotal (site u).fresh (site u).gates (site u).outputs (site u).width (site u).off (site u).ell
      (site u).control (site u).profile (site u).claims (site u).pad raw (site u).actual input
    simpa only [(site u).origin,address u,copyAt u,entered u] using out
  have pointers (u : Fin (R+1)) := (site u).input.signed_host_pointers
  have first : frame+112≤next := by simpa only [(site anchor).origin] using (site anchor).placement.rawStart
  have normal (u : Fin (R+1)) : hdr(u)=reported := by
    funext j
    have actualNative := native u
    have retained := actualNative.original_directory D pp lp (mid u) first scratch (by have := room.controlEnd; omega)
    exact NativeDemands.placed_bundle_header N cell aux siteID edgeID portID D original live gap fields (x u) (net u)
      codes fieldRoom frame geoOrigin (ar).hostDirectory (ar).cellBank (ar).cellStride w (readings (before u))
      (readings (mid u)) (readings (W(u)).dataInput) shape liveWidth (img u) (placement u) (privateRoom u) retained.1
      retained.2 j
  have observed := writer.frozen_control_tests_at task N cell aux siteID edgeID portID fields original (live ∘ finProdFinEquiv.symm)
    shape valid il (fun u => readings (prev u)) (fun u => dir(u)) rows im packing before mid x (fun u => published(u))
    (fun u => W(u)) symbols handoff receipt entered (fun u => (site u).receipt.done.emission.demand.ready)
    (fun u => (site u).receipt.done.emission.demand.records) shared fits phys (fun u => (site u).origin.symm) space rfl
    (fun u k hk => by simpa only [signedChooserLayout,entered u] using low u k hk) native
    (fun u => by simpa only [signedChooserLayout,(site u).origin] using pointers u) net codes fieldRoom
    (fun u => published_routing_header pp lp
      (placement u) (head u) first scratch) img room first scratch payload rank ctrlFit boot placement hd keysFit descFit
    scanFit copies strides capacity controls sorted

  let sourceProg := fun u : Fin (R+1) => task.openInputs u.val frame (tables).ends ctrl (tables).livePairs
    (D.teams*D.sites) D.entries bankBits (cell ∘ original) (hdr(u))
  let actualProg := fun u : Fin (R+1) => task.openInputs u.val frame (tables).ends ctrl (tables).livePairs
    (D.teams*D.sites) D.entries bankBits (cell ∘ original) reported
  have same : sourceProg=actualProg := funext fun u => congrArg (task.openInputs u.val frame (tables).ends ctrl
    (tables).livePairs (D.teams*D.sites) D.entries bankBits (cell ∘ original)) (normal u)
  let result := fun (prog : Fin (R+1) → OpenSuffix.Inputs) =>
    OpenSuffix.ControlFamily prog F.pub F.macros F.finalRegs F.output
        (NativeAssignments.RoutedPins N cell owners (packedSlotEmbedding N cell ord labels (ar).header.blocks ((ar).h*(ar).b) packing) q) ∧
      ∀ u,FrozenControlReadback task (prog u) u.val frame (F.pub u 0).val ctrl (tables).ends (tables).livePairs
        (D.teams*D.sites) D.entries (D.directory pp lp).length w (fun c => suppliedSize N cell c)
        (readings (W(u)).dataInput) (readings (F.output u))
  exact Eq.mp (congrArg result same) observed

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReplayOpeningReadback.lean
section

/-! # Read the observed opener at its common published frame -/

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


/-- A common physical opener provides the controls and exact owned memory at
every selected processor, with its published frame and geometry origin. -/
theorem candidateReportOpening_of_readback
    (q : NativeAssignments.Routed (blocks:=t.cube.header.blocks) (K:=t.cube.K)
      (h:=t.cube.h) (b:=t.cube.b) (s:=t.cube.s) owns)
    (atOrigin : ℕ) (origins : ∀ u, origin u=atOrigin) (count : ℕ) :
    let tables := bases atOrigin t.cube.cables t.cube.cells d.entries
    let ctrl := controlsBase atOrigin t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
    let physical := fun u : Fin (R+1) => t.openInputs u.val initialBase tables.ends ctrl tables.livePairs
      (d.teams*d.sites) d.entries b host hdr
    (OpenSuffix.ControlFamily physical ep em er out (NativeAssignments.RoutedPins N cell owns slot q) ∧
      ∀ u, FrozenControlReadback t (physical u) u.val initialBase (ep u 0).val ctrl tables.ends tables.livePairs
        (d.teams*d.sites) d.entries count w (fun c => suppliedSize N cell c)
        (readings (site u).receipt.history.dataInput) (readings (out u))) →
    CandidateReportOpening N t cell recv size raw site origin state host hdr body factors slot
      (b:=b) (ep:=ep) (em:=em) (er:=er) (out:=out) q := by
  intro ptr ctl physical observed
  have eqProg (u : Fin (R+1)) : prog(u)=physical u := by
    dsimp only [physical,ctl,ptr]
    rw [(site u).origin,origins u]
  refine ⟨?_,fun u => ?_⟩
  · change OpenSuffix.ControlFamily (fun u : Fin (R+1) => prog(u)) ep em er out _
    rw [show (fun u : Fin (R+1) => prog(u))=physical from funext eqProg]
    exact observed.1
  · change FrozenControlEntry t (prog(u)) (base(u)) (ep u 0).val (ctl(u)) (tables(u)).ends w _ _ _
    rw [eqProg u,(site u).origin,origins u]
    exact (observed.2 u).owned

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end
