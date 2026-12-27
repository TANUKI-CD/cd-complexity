-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalJointPublishedPinWriter
import OAI.Computability.BorderVNP.DiagonalSignedCalibratedWriters
import OAI.Computability.BorderVNP.DiagonalCalendarPairCapacity
import OAI.Computability.BorderVNP.DiagonalSelectedPhaseWindows
import OAI.Computability.BorderVNP.DiagonalIssuedSourceGeometry
import OAI.Computability.BorderVNP.DiagonalBareTupleReportCut
import OAI.Computability.BorderVNP.DiagonalReportEmissionOwners
import OAI.Computability.BorderVNP.DiagonalSignedIssuedReportBodies
import OAI.Computability.BorderVNP.DiagonalSignedReportFragmentHeader
import OAI.Computability.BorderVNP.DiagonalLocalPacketFinish
import OAI.Computability.BorderVNP.DiagonalSourceReportVisitWords
import OAI.Computability.BorderVNP.DiagonalRoutedSourceReports
import OAI.Computability.BorderVNP.DiagonalEmittedReportFrame
import OAI.Computability.BorderVNP.DiagonalReturnedWriterReportFrame
import OAI.Computability.BorderVNP.DiagonalCalendarSourceCellMarks
import OAI.Computability.BorderVNP.DiagonalCalendarArgumentScalars
import OAI.Computability.BorderVNP.FragmentTaskDirectoryFields
import OAI.Computability.BorderVNP.DiagonalIssuedHeaderAtRoster
import OAI.Computability.BorderVNP.DiagonalIssuedChargeDomains
import OAI.Computability.BorderVNP.DiagonalCommonHeaderExtent
import OAI.Computability.BorderVNP.DiagonalJointCalibratedClocks
import OAI.Computability.BorderVNP.DiagonalReferenceDeclaredGroup
import OAI.Computability.BorderVNP.DiagonalPublishedFrontWindows

set_option cleanup.letToHave false
set_option Elab.async true

-- OAI/Computability/BorderVNP/DiagonalCalendarPostOperandsFromFeasibility.lean
section

/-! # The deployed physical post operands on an original positive processor prefix -/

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
local_atom "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local_atom "x₁" => fun _ : Unit => false

local_atom "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local_atom "selectedSites" => cal.frozenSites grid qpos position chart reader chargeFit
local_atom "table₁" => (located₁).raw.reserve ceiling₁
local_atom "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local_atom "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local_atom "fresh₁" => (initial₁).next+7*(directory₁).candidates
local_atom "P₁" => (signedProgram (cube.cubeID paid)).program
local_atom "free₁" => (selectedSites).enrichedFree prog₁ P₁ (l+1) ec₁ ℓ₁
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit

local_atom "hold₁" => cal.frozenRouteBlock chart reader chargeFit
local_atom "boots₁" => cal.frozenSites_boots grid qpos position chart reader chargeFit hold₁
local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local_atom "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local_atom "qdim" => pairedTableParameters (l+1) size₁+Fintype.card identifiers
local notation3 (prettyPrint := false) "fullPin" h => (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode h

open RoutingISA.Evaluator.ScheduleClock TeamContraction.JointHeader
local_atom "wired₁" => CellEntries.SewnTape.wiring (regs:=64) (w:=w₁) (ec:=ec₁)
  (width:=w₁+1) prog₁ (geo₁).fits free₁ pins₁
local_atom "params₁" => pairedTableParameters (l+1) (size₁)
local_atom "scalars₁" => Fintype.card (paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
local_atom "public₁" => ⌈publicWork (cube.pred+1) scales.α (r₁) (l+1) (R₁+1)⌉₊
local_atom "local₁" => ⌈localWork (cube.pred+1) (E+2) scales.α (ξ₁) (r₁) (l+1) (R₁+1)⌉₊
local_atom "route₁" => 512*(cube.pred+1+BorderVNP.Cube.Tally.selectorWidth cube.pred cube.copies cube.h+1)
local_atom "fixed₁" => (CubeConstants.install (cube.cubeID paid)).slots
local_atom "argWidth" => BorderVNP.Cube.Tally.argumentWidth cube.pred cube.b cube.h cube.copies cube.width
local_atom "finish₁" => ScheduleClock.cubeCoefficient cube.pred cube.b cube.h cube.copies cube.width argWidth
local_atom "read₁" => BorderVNP.Cube.TeamRowClock.physicalCoefficient cube.pred cube.b cube.h cube.copies cube.width

local_atom "readerInputs" => Fintype.card (Board.Physical params₁ (budget₁+6) w₁ identifiers)
local_atom "selectedCost" => uniformWindows r₁ (R₁+1) outside₁ public₁ local₁ route₁ fixed₁ finish₁ read₁


local_atom "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local_atom "ctl₁" => RoutingOutputs.controlsBase origin₁
  (selectedTask).cube.cables (selectedTask).cube.cells (directory₁).entries ((directory₁).teams*(directory₁).sites)
local_atom "offsets₁" =>
  (RoutingOutputs.bases origin₁ (selectedTask).cube.cables (selectedTask).cube.cells (directory₁).entries).ends
local_atom "guesses₁" => Fintype.card (Guess (Fin params₁) reader.gridRank
  (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))

local_atom "publicRoute" => routingExtension (signedBudgetWords w₁ outside₁)
  directory₁ origin₁ (selectedTask).cube.cables (selectedTask).cube.cells
local notation3 (prettyPrint := false) "placed₁" u => reader.frozenTaskPlacement selectedTask initial₁ u publicRoute
local notation3 (prettyPrint := false) "pin₁" u => CubeHeaderInstall.pinFields (placed₁ u).extension
  (Allocation.stop fresh₁ cap₁ (table₁).size (located₁).outputs w₁ w₁) (selectedTask).cube.header.d
  ((selectedTask).cube.n+1) ((selectedTask).cube.h*(selectedTask).cube.b) (selectedTask).cube.header.blocks cap₁
  (BorderVNP.Cube.Physical.declarationCap (selectedTask).cube.n (selectedTask).cube.header.d
    (selectedTask).cube.header.blocks (selectedTask).cube.b (selectedTask).cube.h (selectedTask).cube.s)
local_atom "stripe₁" => GeometryAdviceRate.stripeWidth
  (GeometryOutput.packetCount cap₁ (table₁).size (located₁).outputs w₁*w₁) r₁
local notation3 (prettyPrint := false) "fields₁" u => Allocation.fields (pin₁ u) fresh₁ cap₁ (table₁).size
  (located₁).outputs w₁ ((initial₁).literal/4) stripe₁
local notation3 (prettyPrint := false) "packet₁" u => reader.packetAt (ReaderPlacement.inArena initial₁
  (placed₁ u).valuation (placed₁ u).entry (placed₁ u).totals (fields₁ u))


local_atom "ad₁" => adviceOffsetWith (prog₁) r₁ 32 64 w₁ (l+1)
local_atom "rawTally" => SignedTaskArena.rawAddress initial₁
  (selectedTask).cube.header.profile (selectedTask).cube.n (selectedTask).cube.header.d (selectedTask).cube.header.cap

open TeamContraction.JointHeader
local notation3 (prettyPrint := false) "boot(" live ")" => (boots₁).2.choose live

/-- Static feasibility on the actual deployed packet, control pointer and team count. -/
def SignedCalendarAt.NativeWriterFeasibility : Prop :=
  let task := selectedTask
  let sorts := cal.frozenPacketSortShape grid position
  task.DeployedFeasiblePost initial₁ directory₁ ctl₁ cap₁ cube.pred (BorderVNP.Cube.alphabet scales.α (l+1))
        task.cube.header.cap w₁ readerInputs guesses₁ reader.gates pins₁ r₁ sorts.1 sorts.2.1
        (Nat.clog 2 (r₁*(2*l+1)+1)) outside₁
        ⌈publicWork (task.cube.n+1) scales.α r₁ (l+1) (R₁+1)⌉₊
        ⌈localWork (task.cube.n+1) (E+2) scales.α ξ₁ r₁ (l+1) (R₁+1)⌉₊ reader.charge (R₁+1) params₁ scalars₁

/-- All physical requests on the positive starts of the selected calendar. -/
noncomputable def SignedCalendarAt.NativeWriterFamily (live : Fin pins₁ → Bool) : Type :=
  BootedPinStart.OriginalWriterFamily selectedTask (boot(live)) layout₁ hold₁

set_option cleanup.letToHave false in
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 16000 in
/-- At the installed grid, any actual positive startup, original prefix and
observed public fields determine the complete physical post operands. -/
noncomputable def SignedCalendarAt.postOperandsWithFeasible
    (feasible : cal.NativeWriterFeasibility grid qpos position chart reader chargeFit)
    (live : Fin pins₁ → Bool)
    : cal.NativeWriterFamily grid qpos position chart reader chargeFit live :=
  fun x active u fields seen =>
    let b₀ := boot(live)
    let node := b₀ x u
    have keptSource : BootedPinStart.PublishedSourceReadback selectedTask (b₀ x) active u initial₁ fields origin₁
        (6+3*reader.gates+readerInputs) pins₁ :=
      BootedPinStart.PublishedReadbackFamily.readAt selectedTask b₀
        (cal.frozenPublishedReadback grid qpos position chart reader chargeFit hold₁ live)
        x active u fields seen
    have baseAt : (node.start.pub 0).val=(initial₁).frame :=
      congrFun (cal.frozenSites_frames grid qpos position chart reader chargeFit) u
    let request : FragmentRows.WriterPostRequest selectedTask (b₀ x) active u := {
      directory := directory₁
      offsets := offsets₁
      control := ctl₁
      liveStart := (RoutingOutputs.bases origin₁ (selectedTask).cube.cables (selectedTask).cube.cells (directory₁).entries).livePairs
      portCount := (directory₁).teams*(directory₁).sites
      limit := outside₁
      budget := (selectedCost).argumentsCalls
      startup := initial₁
      reserve := cap₁
      «axes» := cube.pred
      groups := BorderVNP.Cube.alphabet scales.α (l+1)
      cap := (selectedTask).cube.header.cap
      query := readerInputs
      guesses := guesses₁
      gates := reader.gates
      indexWidth := pins₁
      parameters := params₁
      scalars := scalars₁
      batch := r₁
      length := l+1
      logPower := E+2
      readerTicks := reader.charge
      alpha := scales.α
      exponent := ξ₁
      wp := (cal.frozenPacketSortShape grid position).1
      wd := (cal.frozenPacketSortShape grid position).2.1
      privateSize := Nat.clog 2 (r₁*(2*l+1)+1)
      fields := fields
      head := baseAt
      feasible := feasible
      destination := origin₁
      readback := keptSource
      team := u
      slot := ad₁
      packet := packet₁ u
      copy := (wiringWith prog₁ P₁ selectedSites pins₁ ℓ₁ (l+1) ec₁ (geo₁).fits).transferFrame u (layout₁).header (initial₁).broadcastBase
      advice := ((initial₁).unitAddresses ad₁ (packet₁ u)).advice
      layout := cal.frozenPublicationPinLayout grid qpos position chart reader chargeFit u
      gap := (selectedTask).p.privateGap
      base := signedBudgetWords w₁ outside₁
      packetOrigin := origin₁
      cables := (selectedTask).cube.cables
      cells := (selectedTask).cube.cells
      rawBase := rawTally
      who := u.val
      subtotal := w₁
      fresh := fresh₁
      areaSlots := cap₁
      gateCount := (table₁).size
      outputs := (located₁).outputs
      width := w₁
      off := (initial₁).literal/4
      stripe := stripe₁
      literal := cal.frozenPublicationLiteral grid qpos position chart reader chargeFit u }
    request

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPublishedPostWriter.lean
section

/-! # The original published writer used by a native post-call request -/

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
open RoutingISA.Transmission TeamContraction.ProcessorSlots TeamContraction.JointHeader
open PackedHistoryCircuit RoutingISA.CompactMachine Diagonal.Layout Routing DiagonalTallyPacketEmit TeamScales BorderVNP.Cube.Tally
set_option maxHeartbeats 3300000
set_option maxRecDepth 7500

variable {a nodes active agent}
variable {D : LengthDeclaration a.cube.n a.cube.header.d} {wire : WireLayout (teams+1) r₀ link} {common : List Bool}
    {publicAt : HeaderExterior wire common → Fin (teams+1) → Arg → Word w}
    {macroAt : HeaderExterior wire common → Fin (teams+1) → TeamOpcode.Macros w 8}
    {regsAt : HeaderExterior wire common → Fin (teams+1) → Bank w}
    {memAt : HeaderExterior wire common → Fin (teams+1) → Memory w}
    (F : PreparationFrame G wire a.cube D common col publicAt macroAt regsAt memAt)
    (origin : HeaderExterior wire common)

/-- The boot and ordered writer selected by the registered source, on its original physical pin return. -/
structure WriterPostRequest.PublishedWriter (request : WriterPostRequest a nodes active agent) where
  /-- Resident processor fields in the allocated packet. -/
  fields : Pins.ProcessorFields (request.startup.operands request.team request.slot request.packet).layout
  /-- Memory at completion of the native geometry return. -/
  geometry : Memory w
  /-- Startup copied the registered header, processor pins and reference data into the published memory. -/
  resident : BootResidence (F:=fields) request.startup request.team request.slot request.packet request.copy request.advice
    (pubs agent) mac request.fields.bits
    (processorMemory (G.processorFields agent col ext (args agent).ibase (args agent).hbase (args agent).starbase) w)
    (regs agent) (active agent).1 geometry
  /-- Dimension of the selected physical network. -/
  dimension : ℕ
  /-- Capacity of its published port identifiers. -/
  portCount : ℕ
  /-- Physical ports of the routed network. -/
  Port : Type
  /-- Enumeration used by the signed directory. -/
  [finite : Fintype Port]
  /-- Number of bits stored on each network port. -/
  portWidth : Port → ℕ
  /-- Physical network being published. -/
  network : Network dimension Port portWidth
  /-- Map from physical sites to cube cells. -/
  cell : network.Site → Fin a.cube.cells
  /-- Cable number of every physical edge. -/
  edgeID : network.Edge ↪ Fin a.cube.cables
  /-- Published identifier of every port. -/
  portID : Port ↪ Fin portCount
  /-- Source site of each private directory entry. -/
  originalSite : Fin F.dataDir.entries → network.Site
  /-- Locations of the live ports in the network. -/
  nativePorts : (Fin F.dataDir.teams × Fin F.dataDir.sites) ↪ Port
  /-- Registers at the end of the profile code. -/
  profileRegisters : Bank w
  /-- Ticks already charged for pin processing. -/
  pinCost : ℕ
  /-- Ticks already charged for profile evaluation. -/
  profileCost : ℕ
  /-- The original pin and profile publish this very directory in the native geometry memory. -/
  published : PublishedPin a F.dataDir network cell edgeID portID originalSite nativePorts request.startup
    request.team request.slot request.packet request.destination request.gap request.copy request.fields.bits
    fields (pubs agent) mac (active agent).1 ((nodes agent).pins (active agent).1).val.2.1
    ((nodes agent).pins (active agent).1).val.2.2 profileRegisters geometry pinCost profileCost
  /-- Native epoch-placement return on the same original pin state. -/
  epoch : Returns epochPlacement (pubs agent) mac ((nodes agent).pins (active agent).1).val.2.1
    ((nodes agent).pins (active agent).1).val.2.2
  /-- Native directory publication after epoch placement. -/
  directory : Returns Packing.Directory.ISA.program (pubs agent) mac epoch.val.2.1 epoch.val.2.2
  /-- Registers before the ordered writer. -/
  writerStart : Bank w
  /-- Registers after the ordered writer. -/
  writerEnd : Bank w
  /-- Memory after the ordered writer. -/
  finalMemory : Memory w
  /-- Native event trace of the ordered writer. -/
  events : List (TeamRAM.Event w)
  /-- The original physical writer begins in the actual directory publication. -/
  writer : WriterHistory a.cube.n (Tally.selectorWidth a.cube.n a.cube.K a.cube.h) (pubs agent) mac writerStart
    directory.val.2.2 events writerEnd finalMemory
  /-- The writer implements the selected frame's directory, allocation, owners and group scan. -/
  written : ReturnedWriters a.cube F.dataDir F.privatePlacement F.livePlacement F.cellOwner D F.group
      (G.pinLayout agent (F.inputBase agent) (F.columnBase agent) (F.referenceBase agent)) writer
  /-- The registered source is read from that writer's shared input. -/
  source : F.source origin agent=readings writer.sharedInput

variable {F origin}

set_option maxHeartbeats 1500000 in
/-- Recover the single typed writer from the original boot, pin, and directory
returns. The physical directory may be named using the calibrated layout. -/
def WriterPostRequest.PublishedWriter.fromPublication (request : WriterPostRequest a nodes active agent)
    {fields : Pins.ProcessorFields (request.startup.operands request.team request.slot request.packet).layout}
    {geometry returned : Memory w} {x : Exterior teams r₀ link → Bool} {headerBits : List Bool}
    {pinReg : Bank w} {pinMem : Memory w}
    (headerEq : headerBits=request.fields.bits) (exteriorEq : x=ext)
    (stateEq : (pinReg,pinMem)=((nodes agent).pins (active agent).1).val.2)
    (geometryEq : geometry=returned)
    (resident : BootResidence (F:=fields) request.startup request.team request.slot request.packet request.copy request.advice
      (pubs agent) mac headerBits
      (processorMemory (G.processorFields agent col x (args agent).ibase (args agent).hbase (args agent).starbase) w)
      (regs agent) (active agent).1 returned)
    {directoryLayout : Packing.Directory.Layout} (same : F.dataDir=directoryLayout)
    {dimension ports : ℕ} {Port : Type} [Fintype Port] {portWidth : Port → ℕ} {N : Network dimension Port portWidth}
    {cell : N.Site → Fin a.cube.cells} {edgeID : N.Edge ↪ Fin a.cube.cables} {portID : Port ↪ Fin ports}
    {original : Fin directoryLayout.entries → N.Site} {live : (Fin directoryLayout.teams × Fin directoryLayout.sites) ↪ Port}
    {registers : Bank w} {pinCost profileCost : ℕ}
    (published : PublishedPin a directoryLayout N cell edgeID portID original live request.startup request.team request.slot request.packet
      request.destination request.gap request.copy headerBits fields (pubs agent) mac (active agent).1
      pinReg pinMem registers geometry pinCost profileCost)
    (epoch : Returns epochPlacement (pubs agent) mac pinReg pinMem)
    (directory : Returns Packing.Directory.ISA.program (pubs agent) mac epoch.val.2.1 epoch.val.2.2)
    {before after : Bank w} {finalMemory : Memory w} {events : List (TeamRAM.Event w)}
    (writer : WriterHistory a.cube.n (Tally.selectorWidth a.cube.n a.cube.K a.cube.h) (pubs agent) mac before directory.val.2.2
      events after finalMemory)
    (written : ReturnedWriters a.cube F.dataDir F.privatePlacement F.livePlacement F.cellOwner D F.group
      (G.pinLayout agent (F.inputBase agent) (F.columnBase agent) (F.referenceBase agent)) writer)
    (source : F.source origin agent=readings writer.sharedInput) : PublishedWriter F origin request := by
  have regEq := congrArg Prod.fst stateEq
  have memEq := congrArg Prod.snd stateEq
  dsimp only [Prod.fst, Prod.snd] at regEq memEq
  subst pinReg pinMem x headerBits returned directoryLayout
  exact {
    fields := fields
    geometry := geometry
    resident := resident
    dimension := dimension
    portCount := ports
    Port := Port
    finite := inferInstance
    portWidth := portWidth
    network := N
    cell := cell
    edgeID := edgeID
    portID := portID
    originalSite := original
    nativePorts := live
    profileRegisters := registers
    pinCost := pinCost
    profileCost := profileCost
    published := published
    epoch := epoch
    directory := directory
    writerStart := before
    writerEnd := after
    finalMemory := finalMemory
    events := events
    writer := writer
    written := written
    source := source }


end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPublishedPostAtGuess.lean
section

/-! # The original published writer on the recovered local guess -/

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
open RoutingISA.Transmission TeamContraction.ProcessorSlots TeamContraction.JointHeader
open PackedHistoryCircuit RoutingISA.CompactMachine Diagonal.Layout Routing DiagonalTallyPacketEmit TeamScales BorderVNP.Cube.Tally
set_option maxHeartbeats 3300000
set_option maxRecDepth 7500

variable {a nodes active agent}
variable {D : LengthDeclaration a.cube.n a.cube.header.d} {wire : WireLayout (teams+1) r₀ link} {common : List Bool}
    {publicAt : HeaderExterior wire common → Fin (teams+1) → Arg → Word w}
    {macroAt : HeaderExterior wire common → Fin (teams+1) → TeamOpcode.Macros w 8}
    {regsAt : HeaderExterior wire common → Fin (teams+1) → Bank w}
    {memAt : HeaderExterior wire common → Fin (teams+1) → Memory w}
    (F : PreparationFrame G wire a.cube D common col publicAt macroAt regsAt memAt)
    (origin : HeaderExterior wire common)

variable {F origin}

set_option maxHeartbeats 1500000 in
/-- Recover the original writer at its physical pin spelling, then identify that spelling
with the local guess of the returning joint preparation. -/
def WriterPostRequest.PublishedWriter.fromPublicationAtGuess (request : WriterPostRequest a nodes active agent)
    {g : Fin (nodes agent).start.guessWidth → Bool}
    (guessEq : g = (active agent).1)
    {fields : Pins.ProcessorFields (request.startup.operands request.team request.slot request.packet).layout}
    {geometry returned : Memory w} {x : Exterior teams r₀ link → Bool} {headerBits : List Bool}
    {pinReg : Bank w} {pinMem : Memory w}
    (headerEq : headerBits=request.fields.bits) (exteriorEq : x=ext)
    (stateEq : (pinReg,pinMem)=((nodes agent).pins g).val.2)
    (geometryEq : geometry=returned)
    (resident : BootResidence (F:=fields) request.startup request.team request.slot request.packet request.copy request.advice
      (pubs agent) mac headerBits
      (processorMemory (G.processorFields agent col x (args agent).ibase (args agent).hbase (args agent).starbase) w)
      (regs agent) g returned)
    {directoryLayout : Packing.Directory.Layout} (same : F.dataDir=directoryLayout)
    {dimension ports : ℕ} {Port : Type} [Fintype Port] {portWidth : Port → ℕ} {N : Network dimension Port portWidth}
    {cell : N.Site → Fin a.cube.cells} {edgeID : N.Edge ↪ Fin a.cube.cables} {portID : Port ↪ Fin ports}
    {original : Fin directoryLayout.entries → N.Site} {live : (Fin directoryLayout.teams × Fin directoryLayout.sites) ↪ Port}
    {registers : Bank w} {pinCost profileCost : ℕ}
    (published : PublishedPin a directoryLayout N cell edgeID portID original live request.startup request.team request.slot request.packet
      request.destination request.gap request.copy headerBits fields (pubs agent) mac g
      pinReg pinMem registers geometry pinCost profileCost)
    (epoch : Returns epochPlacement (pubs agent) mac pinReg pinMem)
    (directory : Returns Packing.Directory.ISA.program (pubs agent) mac epoch.val.2.1 epoch.val.2.2)
    {before after : Bank w} {finalMemory : Memory w} {events : List (TeamRAM.Event w)}
    (writer : WriterHistory a.cube.n (Tally.selectorWidth a.cube.n a.cube.K a.cube.h) (pubs agent) mac before directory.val.2.2
      events after finalMemory)
    (written : ReturnedWriters a.cube F.dataDir F.privatePlacement F.livePlacement F.cellOwner D F.group
      (G.pinLayout agent (F.inputBase agent) (F.columnBase agent) (F.referenceBase agent)) writer)
    (source : F.source origin agent=readings writer.sharedInput) : PublishedWriter F origin request := by
  subst g
  exact fromPublication request headerEq exteriorEq stateEq geometryEq resident same published
    epoch directory writer written source

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalRecoveredFrameCandidate.lean
section

/-! # Retrieving the same arrived candidate along a selected source inverse -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction
open Diagonal.ExternalSew.Fragments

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

/-- Any physical candidate certificate built from the original returned
site, its true writer and its actual owned scanner can be read on the
selected source inverse. The replayed writer here carries all the label,
pin and end-state evidence required by the candidate builder. -/
theorem PreparationFrame.sourceEquiv_recovered_candidate
    (certificate : HeaderExterior L header → NativeAssignments.Routed (b:=sa.cube.b) (s:=sa.cube.s) owners →
      TeamRows.Returns (Fin (R+1)) sa.cube w → Prop)
    (reached : ∀ operands : SharedWords sa.cube decl, let source := F.replay fixed operands
      ∀ (H : Fin (R+1) → TeamHistory w)
        (f : ReturnedDelivery G pin source.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner
          F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
        f.table=F.tab → f.row=F.row → SharedWriters f F.rows (F.source source.1) →
        (∀ u, (H u).pub=pub source.1 u ∧ (H u).macros=mac source.1 u ∧ (H u).history.val.2=(source.2 u).val.2) →
        (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
          (F.guess u) (H u).initial) → f.receivedRows F.rows F.group=operands.val →
        ∀ (route : Matching sa.cube owners decl (f.receivedRows F.rows F.group))
          (endRows : TeamRows.Returns (Fin (R+1)) sa.cube w),
          OwnedHandoff f F.rows (F.source source.1) sa.cube decl F.group template sa.id slots endRows →
          ObservedOwned sa.cube decl F.group endRows owners (f.receivedRows F.rows F.group) route.val →
          certificate source.1 route.val endRows)
    (common : ∀ u, readings (pub z.1 u) 0=publication.frame)
    (space : sa.after.packed ≤ 2^w) (values : CubeConstants.valueBound sa.id<2^w)
    (room : sa.cube.ReplayRoom w publication.frame)
    (scanner : ∀ u : Fin (R+1), sa.cube.ScannerWords (readings (pub z.1 u) 0) u.val decl.1.val
      (fun j => (F.group j).val) (readings (pub z.1 u)) (F.source z.1 u) decl.2)
    (fields : ∀ u, CubeConstants.Fields pack (readings (pub z.1 u) 0) ids (F.source z.1 u))
    (scheduled : F.group=owners q.val.val.1) :
    certificate full.1 q.val.val (visitedOwnedScans (ar:=sa.cube) (visited)) := by
  obtain ⟨H,f,ft,fr,writer,actual,pins,rows,handoff⟩ :=
    publication.replayedOwnershipFull sa fixed S F B q template common space values room scanner fields
  have seen := F.replay_observed_owned sa fixed S B q template slots f writer rows handoff scheduled
  let matching : Matching sa.cube owners decl (f.receivedRows F.rows F.group) :=
    ⟨q.val.val,q.val.property,rows.symm⟩
  have result := reached raw H f ft fr writer actual pins rows matching family handoff seen
  have exterior : full.1=z.1 := Subtype.ext rfl
  have history := F.sourceEquiv_owned_history fixed S B agree q reports
  exact (congrArg₂ (fun site runs => certificate site q.val.val runs) exterior history).mpr result

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedPhysicalReachedCells.lean
section

/-! # Actual reached signed cells from the selected geometric row table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock
open CellSparse CellSparse.Packet CellSparse.Packet.Source SiteWords CellPacket CellPacket.Supplement
open CellPacket.Supplement.Batch TypedTaskBuilder FragmentRows SignedTaskArena DiagonalTallyCellReports DiagonalTallyAllocation

variable {w n p d H description frame ctl offsets : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout}
    {O E : Type} (G : SiteWords.Directory (Fin n) O (a.cube.cells+1)) (ptr : O → E)
    (base : ℕ → ℕ) (slot : O → ℕ) (fs : O → List Factor)
set_option quotPrecheck false
local_atom "top" => descriptorBank (ctl+37) p
local_atom "pubRoom" => a.cube.cells+1+G.words.length+(a.cube.cells+1)≤2^p
local_atom "descRoom" => a.cube.cells+1+(Schema.coords (G.referenceRows ptr).length).length+(a.cube.cells+1)≤2^d

variable {team live ports : ℕ} {source : ℕ → ℕ}
local_atom "R" => a.controlRows team frame offsets ctl live ports

variable {pub : Arg → Word w} {m : Memory w} {s : RoutingISA.Bank w} {mac : TeamOpcode.Macros w 8}
    {banks : CellBanks.Layout} {rl : ReportLayout} {reports : List (ReportCell rl)} {q : ReportCursor}

open BorderVNP.RoutingISA.SparseExterior

set_option maxHeartbeats 1400000 in
/-- Construct the sparse patch on the precise task image supplied by the native
builder. The verified placement, original bodies, actual record stream and the
scheduled private quota then describe the same compact row in both directions
of the signed report correspondence. -/
theorem Published.signed_reached_cells {args : E → ℕ} (out : Published G p d (ctl+37) H ptr args base)
    (addresses : ∀ i, args (ptr i)=slot i) (alloc : ReportAllocation a.before a.after banks rl reports q)
    (seed : PreparedReportInput pub m reports q description) (r : Returns prepareCellReports pub mac s m)
    {fit : f.Fits w (readings r.val.2.2)} {cells : a.fragments.cells=f.cells} (e : SparseEmission a f r.val.2.2 fit cells)
    (place : a.SparsePlacement frame ctl) (gp : SparseGeometry a f offsets ctl)
    (fromControls : ∀ z, ctl+37≤z → z<a.cube.header.header → readings m z=base z)
    (physical : banks.bankStart=a.cube.cellBank) (frameEq : rl.frame=frame)
    (sorted : (R).sorted=top) (padded : (R).padded=2^d)
    (stops : (R).stops=a.cube.cells+1+(Schema.coords (G.referenceRows ptr).length).length)
    (tableRoom : top+2*(2^d)≤a.cube.header.header)
    (ranks : ∀ i : Fin (2^d), base (top+(2^d+i.val))<2^d)
    (controls : (R).Room w) (image : readings m=(R).published source) (fitBefore : a.before.limit<2^w)
    (order : (R).before (readings e.output) (R).cells=reports.length)
    (ordinal : ∀ j : Fin reports.length, reports[j].number=globalCell (R).toLayout (readings e.output) j.val)
    (numeric : ∀ u, a.cube.cellBank≤ slot u ∧ slot u+description≤a.cube.stop)
    (body : ∀ u, H+(boxBody (fs u)).length≤description) (widths : ∀ u, (boxBody (fs u)).length<2^H)
    (reportsAt : ∀ c : Fin a.cube.cells, ∃ b, G.reports c.castSucc=countFields b a.before.bound.gadgets a.before.bound.countWidth)
    (bodiesAt : ∀ c : Fin a.cube.cells, (R).owner (readings e.output) c.val=(R).team →
      ∀ u, Sum.inr u∈G.cellBoxes c.castSucc →
      Delivered (description:=description) (readings r.val.2.2) (slot u) H (fs u))
    {length : ℕ} (hn : 1≤length) (hw : 0<w) (hW : w≤length)
    (scratch : SignedTaskArena.scratchWindow length≤a.p.scratchStride)
    (burst : SignedTaskArena.burstWindow length≤a.p.burstStride)
    (rank : ∀ c c' : Fin a.cube.cells, c<c' →
      readings e.output ((R).sorted+(R).padded+((R).stops+c.val)) < readings e.output ((R).sorted+(R).padded+c'.val)) :
    ∃ hf : pubRoom, ∃ hs : descRoom,
    let raw := readings e.output
    let pl := signedPlaces (ctl:=ctl) (H:=H) G ptr base slot fs (R) raw hf hs
    let p := Terminal.placeAt pl
    let geometry := fun c => (p c).publicBase+((prefixParts (p c)).flatMap Part.publicBuffer).length
    let extra := seedExtras reports q
    TypedBatch.SourceShape pl G ∧
    ∀ (next : Memory w), readings next=(R).toLayout.published raw → (R).toLayout.Room raw w →
      ∃ patch : SparsePatch (w:=w) O (R) raw, patch.built=next ∧ patch.placed=p ∧
        patch.geometry=geometry ∧ patch.extra=extra ∧
      ∀ (data : ℕ → ℕ → Bool) (rows : (i : Fin ((R).before raw (R).cells)) → SparseCell a f r.val.2.2 data i.val),
      (∀ i, (rows i).number.val=globalCell (R).toLayout raw i.val) →
      let field := fun c => (SparseEmission.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl)
        (live:=live) (ports:=ports) e rows c).field
      (∀ c < (R).cells, (R).owner raw c=(R).team →
        let logical := SparseExterior.logicalCell (p c) (extra c) (field c)
        (CompactFrame.pack w (Packet.input logical.directory logical.privateWires (field c).bytes)).length≤TeamScales.width length (1/2) ∧
        logical.directory.ProfileWidths ∧ SparseExterior.clock w logical.directory logical.privateWires (field c)≤length^25) →
      ReachedReportCells (n:=length) e patch rows description := by
  obtain ⟨hf,hs,shape,span,pubEnd,orig,supp,merged⟩ := out.signed_merge_table G ptr base slot fs addresses alloc seed r e
    place gp fromControls physical frameEq sorted padded stops tableRoom ranks controls image fitBefore order ordinal
    numeric body widths reportsAt bodiesAt
  refine ⟨hf,hs,?_⟩
  intro raw pl p geometry extra
  refine ⟨shape,?_⟩
  intro next built taskRoom
  let patch : SparsePatch (w:=w) O (R) raw := ⟨next,p,geometry,extra,taskRoom,built,span⟩
  refine ⟨patch,rfl,rfl,rfl,rfl,?_⟩
  intro data rows rowOrder field paid
  let os := SparseEmission.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl)
    (live:=live) (ports:=ports) e rows
  have budget := produced_call_windows a (R) raw patch.placed patch.geometry patch.extra os hn hw hW scratch burst
    (fun c hc owned => (paid c hc owned).1)
  exact ⟨rowOrder,rank,pubEnd,fun _ _ => rfl,orig,supp,merged patch rfl rfl rfl,budget,paid⟩

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPublishedReachedRows.lean
section

/-! # Source packet markers and sparse cells on one signed typed return -/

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


set_option maxHeartbeats 1600000 in
/-- The original packet arrays, their selected sparse rows and the paid typed
source are recovered together on the actual compact builder RAM. -/
theorem Published.reached_report_fields {args : E → ℕ} (out : Published G p d (ctl+37) H ptr args base)
    (addresses : ∀ i, args (ptr i)=slot i) (alloc : ReportAllocation a.before a.after banks rl reports q)
    (seed : PreparedReportInput pub m reports q description)
    (fit : (f).Fits w mem) (pointer : mem (head+92)=ctl)
    (place : a.SparsePlacement head ctl) (gp : SparseGeometry a f offsets ctl)
    (cc : mem (head+11)=a.cube.cells) {u v k : ℕ} (limit : a.endAddress w u v k<2^w)
    (geometry : TaskSourceGeometry a head offsets ctl mem (some team))
    (fromControls : ∀ z, ctl+37≤z → z<a.cube.header.header → readings m z=base z)
    (physical : banks.bankStart=a.cube.cellBank) (frameEq : rl.frame=head)
    (sorted : (R).sorted=top) (padded : (R).padded=2^d)
    (stops : (R).stops=a.cube.cells+1+(Schema.coords (G.referenceRows ptr).length).length)
    (tableRoom : top+2*(2^d)≤a.cube.header.header)
    (ranks : ∀ j : Fin (2^d), base (top+(2^d+j.val))<2^d)
    (ordered : DescriptorRanks (a.cube.cells+1) (R).stops d (R).sorted base)
    {source : ℕ → ℕ} (controls : (R).Room w) (image : readings m=(R).published source)
    (fitBefore : a.before.limit<2^w)
    (numeric : ∀ i, a.cube.cellBank ≤ slot i ∧ slot i+description≤a.cube.stop)
    (body : ∀ i, H+(boxBody (fs i)).length≤description) (widths : ∀ i, (boxBody (fs i)).length<2^H)
    (reportsAt : ∀ c : Fin a.cube.cells, ∃ b, G.reports c.castSucc=countFields b a.before.bound.gadgets a.before.bound.countWidth)
    (hn : 1≤length) (hw : 0<w) (hW : w≤length)
    (scratch : scratchWindow length≤a.p.scratchStride) (burst : burstWindow length≤a.p.burstStride)

    (e : SparseEmission a f r.val.2.2 fit cc.symm)
    (size : (R).before (readings e.output) (R).cells=reports.length)
    (ordinal : ∀ j : Fin reports.length, reports[j].number=globalCell (R).toLayout (readings e.output) j.val)
    (bodiesAt : ∀ c : Fin a.cube.cells, (R).owner (readings e.output) c.val=(R).team →
      ∀ i, Sum.inr i∈G.cellBoxes c.castSucc → Delivered (description:=description) mem (slot i) H (fs i))
    {data : ℕ → ℕ → Bool} (rows : (i : Fin ((R).before (readings e.output) (R).cells)) →
      SparseCell a f r.val.2.2 data i.val)
    (rowOrder : ∀ i, (rows i).number.val=globalCell (R).toLayout (readings e.output) i.val)
    (paid : ∀ (hf : pubRoom) (hs : descRoom),
      let places := Terminal.placeAt (signedPlaces (ctl:=ctl) (H:=H) G ptr base slot fs (R) (readings e.output) hf hs)
      let fields := SparseEmission.globalCells (team:=team) (frame:=head) (offsets:=offsets) (ctl:=ctl)
        (live:=live) (ports:=ports) e rows
      ∀ c < (R).cells, (R).owner (readings e.output) c=(R).team →
        let logical := SparseExterior.logicalCell (places c) (seedExtras reports q c) (fields c).field
        (CompactFrame.pack w (Packet.input logical.directory logical.privateWires (fields c).field.bytes)).length ≤
          TeamScales.width length (1/2) ∧ logical.directory.ProfileWidths ∧ SparseExterior.clock w logical.directory
            logical.privateWires (fields c).field≤length^25)
    (next : Returns TypedTaskBuilder.program pub mac e.bank e.output)
    (built : readings next.val.2.2=(R).toLayout.published (readings e.output)) :
    ∃ (hf : pubRoom) (hs : descRoom),
      let pl := signedPlaces (ctl:=ctl) (H:=H) G ptr base slot fs (R) (readings e.output) hf hs
      TypedBatch.SourceShape pl G ∧
      ∃ patch : SparsePatch (w:=w) O (R) (readings e.output),
        patch.built=next.val.2.2 ∧ patch.placed=Terminal.placeAt pl ∧ patch.extra=seedExtras reports q ∧
        ReachedReportCells (n:=length) e patch rows description := by
  have fitDesc : descRoom := out.choose_spec.choose
  have marker : (R).stops+(a.cube.cells+1)≤2^d := stops ▸ fitDesc
  have rank := signed_fragment_descriptor_order alloc seed r e place gp base fromControls physical frameEq
    (R) rfl padded (by rw [sorted]; exact Nat.le_add_right ..)
    (by rwa [sorted,padded]) marker ordered
  obtain ⟨hf,hs,shaped,prepare⟩ := out.signed_reached_cells G ptr base slot fs addresses alloc seed r e place gp fromControls
    physical frameEq sorted padded stops tableRoom ranks controls image fitBefore size ordinal numeric body widths
    reportsAt bodiesAt hn hw hW scratch burst rank
  have taskRoom := e.task_room_owned (team:=team) pointer place geometry limit
  obtain ⟨patch,result,moved,_,extras,sourceRows⟩ := prepare next.val.2.2 built taskRoom
  exact ⟨hf,hs,shaped,patch,result,moved,extras,sourceRows data rows rowOrder (paid hf hs)⟩

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPublishedReportArgument.lean
section

/-! # A signed argument preparation from a published packet and a bare report return -/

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

set_option maxHeartbeats 1600000 in
/-- Run the two deterministic producers, using the original ordered packet,
the delivered original boxes and the cell-budget bounds on the sampled report.
This constructs the entire argument input before any later native call. -/
theorem Published.owned_report_argument_input {args : E → ℕ} (out : Published G p d (ctl+37) H ptr args base)
    (addresses : ∀ i, args (ptr i)=slot i) (alloc : ReportAllocation a.before a.after banks rl reports q)
    (seed : PreparedReportInput pub m reports q description)
    (fit : (f).Fits w mem) (pointer : mem (head+92)=ctl) (words : ∀ j : Fin 37, mem (ctl+j.val)=a.controls j.val)
    (place : a.SparsePlacement head ctl) (gp : SparseGeometry a f offsets ctl)
    (cables : (f).host.count=a.cube.cables) (raw : mem (head+9)≤a.cube.maxRows)
    (cc : mem (head+11)=a.cube.cells) {u v k : ℕ} (limit : a.endAddress w u v k<2^w)
    (outer : (R).Fields mem) (word : mem (head+30)=w) (calls : mem (head+14)=a.before.limit)
    (tasks : mem (head+89)=(R).tasks) (geometry : TaskSourceGeometry a head offsets ctl mem (some team))
    (fromControls : ∀ z, ctl+37≤z → z<a.cube.header.header → readings m z=base z)
    (physical : banks.bankStart=a.cube.cellBank) (frameEq : rl.frame=head)
    (sorted : (R).sorted=top) (padded : (R).padded=2^d)
    (stops : (R).stops=a.cube.cells+1+(Schema.coords (G.referenceRows ptr).length).length)
    (tableRoom : top+2*(2^d)≤a.cube.header.header)
    (ranks : ∀ j : Fin (2^d), base (top+(2^d+j.val))<2^d)
    (ordered : DescriptorRanks (a.cube.cells+1) (R).stops d (R).sorted base)
    {source : ℕ → ℕ} (controls : (R).Room w) (image : readings m=(R).published source)
    (fitBefore : a.before.limit<2^w)
    (numeric : ∀ i, a.cube.cellBank ≤ slot i ∧ slot i+description≤a.cube.stop)
    (body : ∀ i, H+(boxBody (fs i)).length≤description) (widths : ∀ i, (boxBody (fs i)).length<2^H)
    (reportsAt : ∀ c : Fin a.cube.cells, ∃ b, G.reports c.castSucc=countFields b a.before.bound.gadgets a.before.bound.countWidth)
    (hn : 1≤length) (hw : 0<w) (hW : w≤length)
    (scratch : scratchWindow length≤a.p.scratchStride) (burst : burstWindow length≤a.p.burstStride)
    (returned : ∀ (e : SparseEmission a f r.val.2.2 fit cc.symm)
      (first : Returns emitBucket pub mac r.val.2.1 r.val.2.2),
      e.bank=first.val.2.1 → e.output=first.val.2.2 →
      let emitted := readings e.output
      (R).before emitted (R).cells=reports.length ∧
      (∀ j : Fin reports.length, reports[j].number=globalCell (R).toLayout emitted j.val) ∧
      (∀ c : Fin a.cube.cells, (R).owner emitted c.val=(R).team → ∀ i, Sum.inr i∈G.cellBoxes c.castSucc →
        Delivered (description:=description) mem (slot i) H (fs i)) ∧
      ∃ (data : ℕ → ℕ → Bool) (rows : (i : Fin ((R).before emitted (R).cells)) → SparseCell a f r.val.2.2 data i.val),
        (∀ i, (rows i).number.val=globalCell (R).toLayout emitted i.val) ∧
        ∀ (hf : pubRoom) (hs : descRoom),
          let places := Terminal.placeAt (signedPlaces (ctl:=ctl) (H:=H) G ptr base slot fs (R) emitted hf hs)
          let fields := SparseEmission.globalCells (team:=team) (frame:=head) (offsets:=offsets) (ctl:=ctl)
            (live:=live) (ports:=ports) e rows
          ∀ c < (R).cells, (R).owner emitted c=(R).team →
            let logical := SparseExterior.logicalCell (places c) (seedExtras reports q c) (fields c).field
            (CompactFrame.pack w (Packet.input logical.directory logical.privateWires (fields c).field.bytes)).length ≤
              TeamScales.width length (1/2) ∧ logical.directory.ProfileWidths ∧
                SparseExterior.clock w logical.directory logical.privateWires (fields c).field≤length^25) :
    Nonempty (SignedPrep.ArgumentInput pub mac r.val.2.1 r.val.2.2) := by
  apply SignedPrep.ArgumentInput.ofOwnedCells (Site:=O) (n:=length) pub mac r.val.2.1 r.val.2.2 a fit pointer words
    place gp cables raw cc limit outer word calls tasks geometry description
  intro first e hb hm next built
  obtain ⟨size,ordinal,bodiesAt,data,rows,rowOrder,paid⟩ := returned e first hb hm
  obtain ⟨_,_,_,patch,result,_,_,facts⟩ := out.reached_report_fields G ptr base slot fs r addresses alloc seed
    fit pointer place gp cc limit geometry fromControls physical frameEq sorted padded stops tableRoom ranks ordered
    controls image fitBefore numeric body widths reportsAt hn hw hW scratch burst e size ordinal bodiesAt rows rowOrder
    paid next built
  exact ⟨patch,result,data,rows,facts⟩

/-- An all-cell bound also supplies the native argument preparation. -/
theorem Published.report_argument_input {args : E → ℕ} (out : Published G p d (ctl+37) H ptr args base)
    (addresses : ∀ i, args (ptr i)=slot i) (alloc : ReportAllocation a.before a.after banks rl reports q)
    (seed : PreparedReportInput pub m reports q description)
    (fit : (f).Fits w mem) (pointer : mem (head+92)=ctl) (words : ∀ j : Fin 37, mem (ctl+j.val)=a.controls j.val)
    (place : a.SparsePlacement head ctl) (gp : SparseGeometry a f offsets ctl)
    (cables : (f).host.count=a.cube.cables) (raw : mem (head+9)≤a.cube.maxRows)
    (cc : mem (head+11)=a.cube.cells) {u v k : ℕ} (limit : a.endAddress w u v k<2^w)
    (outer : (R).Fields mem) (word : mem (head+30)=w) (calls : mem (head+14)=a.before.limit)
    (tasks : mem (head+89)=(R).tasks) (geometry : TaskSourceGeometry a head offsets ctl mem) :
    type_of% (out.owned_report_argument_input (length:=length) G ptr base slot fs r addresses alloc seed fit pointer words place gp
      cables raw cc limit outer word calls tasks (geometry.atTeam team)) :=
  out.owned_report_argument_input (length:=length) G ptr base slot fs r addresses alloc seed fit pointer words place gp
    cables raw cc limit outer word calls tasks (geometry.atTeam team)

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReportArgumentEmission.lean
section

/-! # The physical arrays and paid calls of one issued sparse emission -/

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
    {rl : ReportLayout} (reports : List (ReportCell rl)) (q : ReportCursor)
    (r : Returns prepareCellReports pub mac s m) {team live ports : ℕ}
set_option quotPrecheck false
local_atom "head" => readings pub 0
local_atom "mem" => readings r.val.2.2
local_atom "f" => FragmentRows.Layout.fromFrame head mem
local_atom "R" => a.controlRows team head offsets ctl live ports
local_atom "top" => descriptorBank (ctl+37) p
local_atom "pubRoom" => a.cube.cells+1+G.words.length+(a.cube.cells+1)≤2^p
local_atom "descRoom" => a.cube.cells+1+(Schema.coords (G.referenceRows ptr).length).length+(a.cube.cells+1)≤2^d


/-- The emitted count and row order, original delivered boxes and interpreted
sparse rows of an actual pre-argument report. The bounds cover every owned
cell in every valid realization of the two published directories. -/
def ReportArgumentEmission {fit : (f).Fits w mem} {cc : a.fragments.cells=(f).cells}
    (e : SparseEmission a f r.val.2.2 fit cc) : Prop :=
      let emitted := readings e.output
      (R).before emitted (R).cells=reports.length ∧
      (∀ j : Fin reports.length, reports[j].number=globalCell (R).toLayout emitted j.val) ∧
      (∀ c : Fin a.cube.cells, (R).owner emitted c.val=(R).team → ∀ i, Sum.inr i∈G.cellBoxes c.castSucc →
        Delivered (description:=description) mem (slot i) H (fs i)) ∧
      ∃ (data : ℕ → ℕ → Bool) (rows : (i : Fin ((R).before emitted (R).cells)) → SparseCell a f r.val.2.2 data i.val),
        (∀ i, (rows i).number.val=globalCell (R).toLayout emitted i.val) ∧
        ∀ (hf : pubRoom) (hs : descRoom),
          let places := Terminal.placeAt (signedPlaces (ctl:=ctl) (H:=H) G ptr base slot fs (R) emitted hf hs)
          let fields := SparseEmission.globalCells (team:=team) (frame:=head) (offsets:=offsets) (ctl:=ctl)
            (live:=live) (ports:=ports) e rows
          ∀ c < (R).cells, (R).owner emitted c=(R).team →
            let logical := SparseExterior.logicalCell (places c) (seedExtras reports q c) (fields c).field
            (CompactFrame.pack w (Packet.input logical.directory logical.privateWires (fields c).field.bytes)).length ≤
              TeamScales.width length (1/2) ∧ logical.directory.ProfileWidths ∧
                SparseExterior.clock w logical.directory logical.privateWires (fields c).field≤length^25

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalRoutedReportLabelTransport.lean
section

/-! # Report arrays under equality of the source labels

The selector, owner function and payload stay indexed by the same routed
assignment while the resident writer's cell label is identified with the
label of the issued packet. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments
open DiagonalTallyCellReports ReportDirectory

variable {D R bundles : ℕ} {P : Type} {bits : P → ℕ}
    {ar : CubeArena.Layout} {N : Network D P bits} {cell : N.Site → Fin ar.cells}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    {slot : LiveBit N cell ↪ Slot ar.n ar.header.d ar.header.blocks (ar.h*ar.b)}
    {resident packet : Fin ar.cells → Label (ar.n+1) ar.header.d}
    {charts : Fin (R+1) → ReportLayout} {home : Fin bundles → Fin ar.cells} {bodies : Fin bundles → ReportBundle}
    {supplied wires : ℕ → ℕ} {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners} {u : Fin (R+1)}
    {localChart : ReportLayout} {cells : List (ReportCell localChart)}

local notation3 (prettyPrint := false) "src(" lab ")" =>
  routedSourceReports ar N cell owners slot lab charts home bodies supplied wires

/-- Read the issued and resident labels at one physical routed assignment.
The last equality transports an emitted report back to its resident array. -/
theorem SameReportCells.atPacketLabel (same : SameReportCells cells ((src(resident)).cells q u))
    (accepted : (src(resident)).pins q) (names : packet=resident) :
    (src(packet)).pins q ∧
      SameReportCells cells ((src(packet)).cells q u) ∧ (src(packet)).cells q u=(src(resident)).cells q u := by
  subst packet
  exact ⟨accepted,same,rfl⟩

end RoutingISA.Evaluator.SignedPrep

namespace CellPacketGeometry.History.Native

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock
open CellSparse CellSparse.Packet CellSparse.Packet.Source SiteWords CellPacket CellPacket.Supplement
open TypedTaskBuilder FragmentRows SignedTaskArena DiagonalTallyCellReports DiagonalTallyAllocation

/-- Transport the report list of this emission while fixing its native return,
its memory, and the concrete emitted row object. -/
theorem ReportArgumentEmission.onReportRows
    {w n p d H description ctl offsets length team live ports : ℕ} {a : SignedTaskArena.Layout} {O E : Type}
    {G : SiteWords.Directory (Fin n) O (a.cube.cells+1)} {ptr : O → E} {base : ℕ → ℕ} {slot : O → ℕ}
    {fs : O → List Factor} {pub : Arg → Word w} {m : Memory w} {s : RoutingISA.Bank w} {mac : TeamOpcode.Macros w 8}
    {rl : ReportLayout} {packet resident : List (ReportCell rl)} {q : ReportCursor}
    {r : Returns prepareCellReports pub mac s m}
    {fit : (FragmentRows.Layout.fromFrame (readings pub 0) (readings r.val.2.2)).Fits w (readings r.val.2.2)}
    {cc : a.fragments.cells=(FragmentRows.Layout.fromFrame (readings pub 0) (readings r.val.2.2)).cells}
    {e : SparseEmission a _ r.val.2.2 fit cc}
    (rows : packet=resident)
    (sent : ReportArgumentEmission (p:=p) (d:=d) (H:=H) (length:=length) (description:=description)
      (ctl:=ctl) (offsets:=offsets) (team:=team) (live:=live) (ports:=ports) G ptr base slot fs packet q r e) :
    ReportArgumentEmission (p:=p) (d:=d) (H:=H) (length:=length) (description:=description)
      (ctl:=ctl) (offsets:=offsets) (team:=team) (live:=live) (ports:=ports) G ptr base slot fs resident q r e := by
  subst resident
  exact sent

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarOpeningFields.lean
section

/-! # Opener controls on the resident RAM of the selected calendar -/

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
open scoped Classical BorderVNP.Epoch.Cube

attribute [local irreducible] Nat.clog UniversalMachine.programPrefix logWidth prefixCapacity
  FieldProcessor.freeWidth Fintype.equivFin
set_option maxRecDepth 8000
set_option maxHeartbeats 4500000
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

open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round Cover
open EnrichedOuter

attribute [local instance] portFintype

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

local_atom "physical₁" => cal.frozenSites grid qpos position chart reader chargeFit
local_atom "program₁" => (withStartup (signedBody (cube.cubeID paid))).program
local_atom "names₁" => (cal.frozenWitness).routedFine position
local_atom "sites₁" => (Fintype.equivFin (names₁).Site).toEmbedding
local_atom "edges₁" => (Fintype.equivFin (names₁).Edge).toEmbedding
local_atom "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding

local_atom "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local_atom "table₁" => (located₁).raw.reserve ceiling₁
local_atom "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local_atom "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local_atom "fresh₁" => (initial₁).next+7*(directory₁).candidates
local_atom "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local_atom "route₁" => routingExtension (signedBudgetWords w₁ outside₁)
  directory₁ origin₁ (selectedTask).cube.cables (selectedTask).cube.cells
local notation3 (prettyPrint := false) "placed₁" u => reader.frozenTaskPlacement selectedTask initial₁ u route₁
local notation3 (prettyPrint := false) "pin₁" u => CubeHeaderInstall.pinFields (placed₁ u).extension
  (Allocation.stop fresh₁ cap₁ (table₁).size (located₁).outputs w₁ w₁) (selectedTask).cube.header.d
  ((selectedTask).cube.n+1) ((selectedTask).cube.h*(selectedTask).cube.b) (selectedTask).cube.header.blocks cap₁
  (BorderVNP.Cube.Physical.declarationCap (selectedTask).cube.n (selectedTask).cube.header.d
    (selectedTask).cube.header.blocks (selectedTask).cube.b (selectedTask).cube.h (selectedTask).cube.s)
local_atom "stripe₁" => GeometryAdviceRate.stripeWidth
  (GeometryOutput.packetCount cap₁ (table₁).size (located₁).outputs w₁*w₁) r₁
local notation3 (prettyPrint := false) "fields₁" u => Allocation.fields (pin₁ u) fresh₁ cap₁ (table₁).size
  (located₁).outputs w₁ ((initial₁).literal/4) stripe₁
local notation3 (prettyPrint := false) "packet₁" u => reader.packetAt (ReaderPlacement.inArena initial₁
  (placed₁ u).valuation (placed₁ u).entry (placed₁ u).totals (fields₁ u))

open CellMacro.Generator RoutingISA.CompactMachine

local_atom "blank₁" => TimedProcessor.scaleData (signedProgram (cube.cubeID paid)).program
  (siteLibrary SparseExterior.driver) (fun _ : Fin 8 => some false) (geo₁) (fun _ _ => 0) (fun _ _ => 0)
  (fun _ _ => false) (fun _ _ _ => false)
local_atom "board₁" => Fintype.card (Board.Physical (pairedTableParameters (l+1) (size₁))
  (budget₁+6) w₁ (paid.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width))
local_atom "guessBoard" => Fintype.card (Guess (Fin (pairedTableParameters (l+1) (size₁)))
  reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))
local_atom "ordinary₁" => SignedTaskArena.withOrdinary blank₁ (fun _ => selectedTask) initial₁
  (fun _ => origin₁) (fun _ => 0) (fun _ => board₁) (fun _ => guessBoard) (fun _ => reader.gates)
local_atom "ad₁" => adviceOffsetWith (prog₁) r₁ 32 64 w₁ (l+1)

open Packing.RoutingOutputs

/-- Read the actual issued opening fields from the returning native startup.
All word bounds and capacities come from the same chosen report room. -/
theorem SignedCalendarAt.frozenOpeningFields (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1))
    (u : Fin (R₁+1)) {k : ℕ} (pf : Pins.ProcessorFields ((initial₁).operands u ad₁ (packet₁ u)).layout)
    (f : BroadcastFrame) (advice : AdviceLayout) (lib : TeamOpcode.Macros w₁ 8) (bits : List Bool)
    (init : Memory w₁) (bank : Bank w₁) (guess : Fin k → Bool) (after : Memory w₁)
    (resident : BootResidence (F:=pf) initial₁ u ad₁ (packet₁ u) f advice ((physical₁).publicWords u)
      lib bits init bank guess after) :
    let a := initial₁
    let t := selectedTask
    let dir := directory₁
    let ptr := RoutingOutputs.bases origin₁ t.cube.cables t.cube.cells dir.entries
    let ctrl := RoutingOutputs.controlsBase origin₁ t.cube.cables t.cube.cells dir.entries (dir.teams*dir.sites)
    t.OpenFields u.val a.frame ptr.ends ctrl ptr.livePairs (dir.teams*dir.sites) dir.entries (readings after) := by
  let room := cal.frozenPublicationRoom grid qpos position chart reader chargeFit routing
  obtain ⟨actual,installed,fits⟩ := cal.frozenSites_publication_operands grid qpos position chart reader chargeFit u room.1
  rw [actual] at resident
  exact BootResidence.open_fields (selectedTask) (initial₁) u ad₁ (packet₁ u) directory₁
    ((ordinary₁).publicWords u) (signedBudgetWords w₁ outside₁) origin₁ _ w₁ fresh₁ cap₁ (table₁).size
    (located₁).outputs w₁ ((initial₁).literal/4) stripe₁ rfl installed fits resident
    (by
      rw [(located₁).reserved_size]
      exact cal.frozenReportOpenRoom grid qpos position chart reader chargeFit)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalIssuedHeaderPostFamily.lean
section

/-! # The measured post-call assertion on the issued roster -/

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
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (privateSize : TeamScales.width n (1/2) ≤ burst)

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
    (roster : SourceRoster core d symbols) (taskBase : ℕ)

variable (routed : decoder.RosterRoutes limit burst privateSize core roster taskBase)

open RoutingISA.Evaluator.ScheduleClock RoutingISA.SignedTaskArena

variable (task : SignedTaskArena.Layout) (A : StartupArena) (cost : PhaseCharges)
    (entryWords indexBits tallyDim subt P L₀ F H : ℕ)

attribute [local irreducible] PinStart.ChargedPost routedBareTuple

set_option cleanup.letToHave false in
set_option maxRecDepth 6500 in
set_option maxHeartbeats 1200000 in
/-- The complete native post-call charges at the original tuples of this roster. -/
def PreparedHistoryDecoder.allPostsAtRoster : Prop :=
  AllIssuedPost (id:=id) (B:=B) (routed:=routed) (task:=task) (A:=A) (cost:=cost)
    (entryWords:=entryWords) (indexBits:=indexBits) (tallyDim:=tallyDim) (subt:=subt)
    (P:=P) (L₀:=L₀) (F:=F) (H:=H)

set_option cleanup.letToHave false in
set_option maxRecDepth 6500 in
set_option maxHeartbeats 1200000 in
/-- Collect the scalar charge established at each observed header in the normal
native clock's family, at the same original joint preparation and team. -/
theorem PreparedHistoryDecoder.allPostsOfHeaderAssertions :
    decoder.HeaderAssertions limit burst privateSize core roster taskBase routed
      (fun x active u _ _ => PinStart.ChargedPost id (fun v => (B x v).start) cost.argumentsCalls task A
        entryWords indexBits tallyDim subt P L₀ F H active u) →
      decoder.allPostsAtRoster limit burst privateSize core roster taskBase routed task A cost
        entryWords indexBits tallyDim subt P L₀ F H := by
  intro measured
  exact fun f u => measured f u

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedSharedCandidate.lean
section

/-! # Preparing the true physical rows of one admissible signed declaration -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Tally JointHeader PackedHistoryCircuit LocalRow

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (skeleton : WireLayout (R+1) r link) (header : List Bool) (len : header.length=skeleton.header)
    (ar : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)
    (frame : ℕ) (owner : ℕ → Fin (R+1)) (group : Fin ar.header.d → Fin (R+1))
    (word : Broadcast ar.n ar.header.d ar.header.cap)

local_atom "X" => HeaderExterior skeleton header
local_atom "decl" => Prod.mk (Fin.ofNat (ar.n+1) (readCode (ar.n+1) word.1))
  (fun (p : Sym2 (Fin ar.header.d)) (j : Fin (ar.n+1)) => readCode (ar.header.cap+1) (word.2 p j))
local_atom "tab" => ar.table frame ((D.directory pp lp).length+ar.header.d.choose 2)
local notation3 (prettyPrint := false) "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation3 (prettyPrint := false) "BF" u => G.transferFrame u skeleton.header (dst u)

variable (pub : HeaderExterior skeleton header → Fin (R+1) → Arg → Word w)
    (mac : HeaderExterior skeleton header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior skeleton header → Fin (R+1) → Bank w) (mem : HeaderExterior skeleton header → Fin (R+1) → Memory w)
    (epoch : ∀ x u, Returns epochPlacement (pub x u) (mac x u) (reg x u) (mem x u))
    (published : ∀ x u, Returns Packing.Directory.ISA.program (pub x u) (mac x u)
      (epoch x u).val.2.1 (epoch x u).val.2.2)

/-- Widening the two route legs preserves the exact preceding header-copy
returns, including their original stream and final RAM. -/
def ReturnedHeaders.relayout {a b : WireLayout (R+1) r link} (eqn : b.header=a.header)
    {ext : Exterior R r link → Bool} (h : ReturnedHeaders G pin ext a w) : ReturnedHeaders G pin ext b w :=
  { h with resident := by simpa only [eqn] using h.resident
           room := by simpa only [eqn] using h.room }

set_option maxHeartbeats 3500000
set_option maxRecDepth 6000

include len in
/-- A single static allocation computed from the reference return serves every
exterior reading the same raw header. Each attached physical receipt is the
one executed at that exterior and team by the native directory and writer. -/
theorem signed_shared_candidate
    (received : ∀ (x : X) u, SignedPrep.HeaderWriterReceipt ar D pp lp owner decl group (PL u) (BF u)
      (pub x u) (mac x u) (published x u).val.2.1 (published x u).val.2.2)
    (empty : ∀ x u, (epoch x u).val.1.flatMap TeamRAM.Event.choices=[])
    {α ξ : ℝ} {scale : ℕ} (fit : Diagonal.RouteTableInputs ar D α ξ scale w frame link)
    (base : ∀ x u,(pub x u 0).val=frame) (pointers : ∀ x u, TablePointers tab (readings (published x u).val.2.2))
    (sources : ∀ (x : X) u, ProfileRouteInputs (G.processorFields u pin x.val (ib u) (hb u) (sb u))
      (BF u) (pub x u) (guess u) (published x u).val.2.2)
    (inputRoom : ∀ (x : X) u, (G.processorFields u pin x.val (ib u) (hb u) (sb u)).header.length ≤ frame)
    (subRoom : ∀ u, frame+13 < ib u ∧ ib u+(PL u).count ≤ ar.header.header)
    (frameFit : ∀ x u, (BF u).Fits w (pub x u 0).val)
    (copied : ∀ x : X,ReturnedHeaders G pin x.val skeleton w)
    (x₀ : X) {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (id : I ↪ ℕ) (widths : I → ℕ)
    (slotted : Memory w) (dest : ℕ) (P : SlottedWriter ar D pp lp (PL 0) (pub x₀ 0) slotted dest cell id widths)
    (start : (published x₀ 0).val.2.2 = Packing.Directory.ISA.publish slotted (pub x₀ 0 0).val dest (D.directory pp lp))
    (processors : D.processors=r) (literal : D.literal=G.program.length+t) (sourceTeams : D.teams=R+1)
    (literalRoom : D.literal ≤ TeamScales.literal α scale) (headerRoom : (skeleton.header:ℝ) ≤ r*(scale:ℝ)^(24/25:ℝ))
    (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ) (profile : List Bool)
    (claims : List (List Bool)) (pad : ℕ)
    (room : SignedPrep.PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub x₀ 0) (slotted:=slotted)
      (base:=dest) (BF 0) old fresh gates outputs bitWidth off ell controls profile claims pad word R (TeamScales.exterior ξ r scale))
    (valid : declarationInRange word) :
    ∃ (wire : WireLayout (R+1) r link) (same : wire.header=skeleton.header),
      let back := (HeaderExterior.changeLayout skeleton wire same header).symm
      ∃ F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back),
        PreparationFrame.WriterProjection G wire ar D pp lp owner decl group frame header pin guess dst ib hb sb
          (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back) (fun x u => epoch (back x) u)
          (fun x u => published (back x) u) (fun x u => (received (back x) u).endReg)
          (fun x u => (received (back x) u).out) (fun x u => (received (back x) u).events)
          (fun x u => (received (back x) u).history) F := by
  let H := fun u => (received x₀ u).history
  let label := (received x₀ 0).labeling
  obtain ⟨wire,same,calibrated⟩ := signed_reference_writer_layout fit H (base x₀) (pointers x₀)
    (sources x₀) (inputRoom x₀) subRoom (frameFit x₀) cell id widths slotted dest P start processors literal sourceTeams
    literalRoom headerRoom old fresh gates outputs bitWidth off ell controls profile claims pad word room owner group
    valid label.val.2.2 label.property (fun c => by rw [←base x₀ 0]; exact (received x₀ 0).owners c)
    (by funext j; rw [←base x₀ 0]; exact (received x₀ 0).groups j) (fun u => (received x₀ u).done)
  refine ⟨wire,same,?_⟩
  let back := (HeaderExterior.changeLayout skeleton wire same header).symm
  let e := fun (x : HeaderExterior wire header) u => epoch (back x) u
  let p := fun (x : HeaderExterior wire header) u => published (back x) u
  let A := fun (x : HeaderExterior wire header) u => received (back x) u
  have source (x : HeaderExterior wire header) u : ProfileRouteInputs
      (G.processorFields u pin x.val (ib u) (hb u) (sb u)) (G.transferFrame u wire.header (dst u))
      (pub (back x) u) (guess u) (p x u).val.2.2 := by rw [same]; exact sources (back x) u
  have room' (x : HeaderExterior wire header) u : (G.transferFrame u wire.header (dst u)).Fits w (pub (back x) u 0).val := by
    rw [same]; exact frameFit (back x) u
  let hdrs := fun x : HeaderExterior wire header => (copied (back x)).relayout G pin same
  let F := PreparationFrame.ofReferenceWriters G wire ar D pp lp owner decl group frame header (len.trans same.symm)
    pin guess dst ib hb sb (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back) e p (fun x u => (A x u).endReg)
    (fun x u => (A x u).out) (fun x u => (A x u).events) (fun x u => (A x u).history)
    (fun x => empty (back x)) (fun x u => (A x u).done) fit room.teamArena.symm calibrated (fun x => base (back x))
    (fun x => pointers (back x)) source (fun x => inputRoom (back x)) subRoom room' cell id widths P.placement
    P.destinations P.slabs processors literal hdrs
  exact ⟨F, PreparationFrame.reference_sources G wire ar D pp lp owner decl group frame header (len.trans same.symm)
    pin guess dst ib hb sb (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back) e p (fun x u => (A x u).endReg)
    (fun x u => (A x u).out) (fun x u => (A x u).events) (fun x u => (A x u).history)
    (fun x => empty (back x)) (fun x u => (A x u).done) fit room.teamArena.symm calibrated (fun x => base (back x))
    (fun x => pointers (back x)) source (fun x => inputRoom (back x)) subRoom room' cell id widths P.placement
    P.destinations P.slabs processors literal hdrs⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end
