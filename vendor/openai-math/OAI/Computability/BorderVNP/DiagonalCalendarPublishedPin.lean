-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
import OAI.Porting.LocalNotation
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalCalendarNativePublishCells
import OAI.Computability.BorderVNP.DiagonalCalendarSourceCellMarks
import OAI.Computability.BorderVNP.DiagonalCalendarHeaderBoot
import OAI.Computability.BorderVNP.DiagonalCalendarMeanPairCapacity
import OAI.Computability.BorderVNP.DiagonalCalendarPlannerNetwork
import OAI.Computability.BorderVNP.DiagonalCalendarEarlyParameters
import OAI.Computability.BorderVNP.DiagonalCalendarArgumentScalars
import OAI.Computability.BorderVNP.PackedFrozenDirectoryPublication
import OAI.Computability.BorderVNP.DiagonalCalendarJointPrefixEarly
import OAI.Computability.BorderVNP.DiagonalCalendarPlannerFrameInputs

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalCalendarPublishedPin.lean
section

/-! # Publication of the free directory at the chosen positive calendar boot -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open private profileAtGuessWidth from OAI.Computability.BorderVNP.DiagonalDeployedFrozenPrefixWriter

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding RoutingISA.Pins VPVNP.BurstRAM RoutingISA.CompactMachine TeamSite
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 7000
set_option maxHeartbeats 1900000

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


open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round Cover
open EnrichedOuter

attribute [local instance] portFintype
local_atom "plan₁" => cal.seed.choose
local_atom "wr₁" => cal.seed.choose_spec.choose
local_atom "inputs₁" => grid.packet_inputs φ q adv c charge factor coeff cal.output
  (tape₁) (grid.template_directory (pins₁) (geo₁)).1 grid.link_eq.symm (order₁) position description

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
local_atom "task₁" => b.frozenSignedTask cube (l+1) l (size₁) header (initial₁)
  (dir₁) cap₁ ceiling₁ (located₁).outputs (w₁) (located₁).directories


local_atom "physical₁" => cal.frozenSites grid qpos position chart reader chargeFit
local_atom "program₁" => (withStartup (signedBody (cube.cubeID paid))).program
local_atom "wired₁" => wiringWith (prog₁) (program₁) physical₁ (pins₁) (ℓ₁) (l+1) ec₁ (geo₁).fits
local notation3 (prettyPrint := false) "emission₁" late => SeedPlan.locatedFrozenEmission (tape₁) (order₁) position
  cal.frozenWitness cube b (initial₁) l (size₁) coeff grid.count grid.block_pos (grid.block_le.trans_eq grid.link_eq)
  grid.sites_pos inputs₁ late
local_atom "names₁" => (cal.frozenWitness).routedFine position
local_atom "sites₁" => (Fintype.equivFin (names₁).Site).toEmbedding
local_atom "edges₁" => (Fintype.equivFin (names₁).Edge).toEmbedding
local_atom "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local_atom "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local_atom "x₁" => fun _ : Unit => false
local_atom "base₁" => (plan₁).frozenStart (tape₁) (order₁) position Unit
local_atom "widths₁" => fun i => Fintype.card (Machine.Guess S (d₁+1)
  (fun _ _ => 60*logWidth (r₁) (l+1)) i)
local_atom "slots₁" => fun i => Fintype.equivFin (Machine.Guess S (d₁+1)
  (fun _ _ => 60*logWidth (r₁) (l+1)) i)
local_atom "head₁" => WorkWords.grouped (CoverScale.sites (Cube D) (d₁+1))
  (copies₁*GridHosts.inputBlockWidth (r₁) (l+1) axes d₁)
local_atom "key₁" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d₁))
local_atom "fmt₁" => Boundary.seedFormat (tape₁) (order₁) position copies₁
local_atom "steps₁" => (plan₁).compiled.tapeSteps (fmt₁) (head₁) (key₁) wr₁ hm
local_atom "hist₁" => compile steps₁ T₁ le_rfl (repeatLeaf (fan S) base₁ T₁)
local_atom "cells₁" => CoverScale.sites (Cube D) (EnrichedOuter.depth S (d₁+1) T₁)
local_atom "fit₁" => (plan₁).profile_order_fits widths₁ slots₁
local_atom "readOrder" => broadcastOrder (fan S) widths₁ slots₁ T₁
local notation3 (prettyPrint := false) "seed₁" v => (plan₁).frozenLeaf (tape₁) (order₁) position cal.frozenWitness tag₁
  sites₁ edges₁ ports₁ v x₁
local_atom "geoSeed" => ((plan₁).execute (tape₁) (order₁) position Unit).choose
local notation3 (prettyPrint := false) "code₁" v => (plan₁).compiled.machine.nativeCode (seed₁ v) geoSeed x₁ rfl widths₁ slots₁ fit₁

local_atom "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local_atom "selectedSites" => cal.frozenSites grid qpos position chart reader chargeFit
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


local_atom "registers₁" => (physical₁).registers
local_atom "mac₁" => TeamSiteEvents.macros (w:=w₁) (siteLibrary SparseExterior.driver) (nativeClock (l+1))
local_atom "blank₁" => TimedProcessor.scaleData (signedProgram (cube.cubeID paid)).program
  (siteLibrary SparseExterior.driver) (fun _ : Fin 8 => some false) (geo₁) (fun _ _ => 0) (fun _ _ => 0)
  (fun _ _ => false) (fun _ _ _ => false)
local_atom "board₁" => Fintype.card (Board.Physical (pairedTableParameters (l+1) (size₁))
  (budget₁+6) w₁ (paid.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width))
local_atom "guessBoard" => Fintype.card (Guess (Fin (pairedTableParameters (l+1) (size₁)))
  reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))
local_atom "ordinary₁" => SignedTaskArena.withOrdinary blank₁ (fun _ => selectedTask) initial₁
  (fun _ => origin₁) (fun _ => 0) (fun _ => board₁) (fun _ => guessBoard) (fun _ => reader.gates)
local_atom "loc₁" => fun j : Fin (R₁+1) => ReaderPlacement.inArena initial₁
  (placed₁ j).valuation (placed₁ j).entry (placed₁ j).totals (fields₁ j)
local_atom "ad₁" => adviceOffsetWith (prog₁) r₁ 32 64 w₁ (l+1)
local_atom "headers₁" => JointHeader.PositiveFields cap₁ (selectedTask).cube.n
  (selectedTask).cube.header.d (selectedTask).cube.header.cap (R₁+1) (selectedTask).dim (b.physical.tally (l+1))
open Packing.CellAddresses Packing.RoutingOutputs Packing.CellAddressPhysical
open ExternalSew.RowTrace ExternalSew.FieldExport GridHosts Packing.DeckGrid
open CellEntries JointHeader Routing

local_atom "address₁" => fun u : Fin (R₁+1) => (initial₁).unitAddresses ad₁ (packet₁ u)
local notation3 (prettyPrint := false) "frame₁" u => (wired₁).transferFrame u (layout₁).header (initial₁).broadcastBase
local_atom "owners₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local_atom "free₁" => (physical₁).enrichedFree prog₁ program₁ (l+1) ec₁ ℓ₁
local notation3 (prettyPrint := false) "netAt[" v "," h "]" =>
  EnrichedTape.network (pins:=pins₁) prog₁ (geo₁).fits position free₁ grid.count
    (plan₁).compiled.machine (seed₁ v) rfl h
local notation3 (prettyPrint := false) "stageAt[" v "," h "]" => ((packHistory (seed₁ v) (plan₁).compiled.machine.epoch T₁).term h).val
local notation3 (prettyPrint := false) "cellsAt[" v "," h "]" => fun site : (netAt[v,h]).Site =>
  owners₁ (reduceMove (EnrichedOuter.depth S (d₁+1) T₁) ((stageAt[v,h]).route.origin site))
local_atom "params₁" => (⟨R₁,r₁,(wired₁).program.length+(cutWidth (l+1)+extra₁),ℓ₁,
  GridHosts.inputBlockWidth r₁ (l+1) axes d₁,tiles⟩ : FieldExport.Params)
local_atom "valid₁" => (⟨grid.block_pos,grid.block_le.trans_eq grid.link_eq,
  gridRoom wired₁ Fintype.card_pos⟩ : (params₁).Valid)
local notation3 (prettyPrint := false) "edgesAt[" v "," h "]" => mergedEdges params₁ valid₁ ((stageAt[v,h]).rows.edge)
local_atom "portsAt" => (finProdFinEquiv : FreeBlock R₁ tiles ≃ Fin ((R₁+1)*tiles)).toEmbedding
local notation3 (prettyPrint := false) "hostsAt[" v "," h "]" => originalDescriptionRows (plan₁).compiled.machine (seed₁ v) h dir₁ rfl order₁
local_atom "livePorts" => (Equiv.refl (FreeBlock R₁ tiles)).toEmbedding
local_atom "lib₁" => install SparseExterior.driver (l+1) mac₁
local notation3 (prettyPrint := false) "nativeTime" u => jointBudget (packet₁ u).bits.length w₁+(frame₁ u).readTicks+2+
  ((pinSetup.slots+17*((initial₁).operands u ad₁ (packet₁ u)).layout.count+1)+GeometryAdviceRate.ticks
  ceiling₁ cap₁ (located₁).outputs w₁ w₁)
local_atom "concreteTask" => (selectedTask).withNetwork
  (Fintype.card (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1)))
  ((boundaryShape S (d₁+1) T₁).edges+4*(R₁+1)*tiles)

set_option maxHeartbeats 13000000 in
set_option maxRecDepth 10000 in
/-- The returned state of this pinned team contains its reference packet,
the emitted geometry, and the directory published at its actual addresses. -/
def SignedCalendarAt.PublishedSiteAt
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (h : (packHistory (seed₁ values) (plan₁).compiled.machine.epoch T₁).Index)
    (p : headers₁) (pin : Fin pins₁ → Bool) (wire : HeaderExterior layout₁ p.bits) (u : Fin (R₁+1))
    (node : BootedPinStart SparseExterior.driver wired₁ (physical₁).publicWords registers₁ address₁ pin wire.val u)
    (g : Fin node.start.guessWidth → Bool) : Prop :=
      let fs := (wired₁).processorFields u pin wire.val ((address₁ u).ibase) ((address₁ u).hbase) ((address₁ u).starbase)
      let pub := (physical₁).publicWords u
      let bank := (physical₁).registers u
      let init := processorMemory fs w₁
      let pk := packet₁ u
      let op := (initial₁).operands u ad₁ pk
      ∃ (pf : Pins.ProcessorFields op.layout) (ret : Returns (withStartup pinGeometry) pub lib₁ bank init),
        HEq pf fs ∧
        ProfilePaths (withStartup pinGeometry) op.layout.guessWidth pub lib₁ bank init True (nativeTime u) origin₁
          (nativeTableWords table₁ ((code₁ values) h).val)
          (BootResidence (F:=pf) initial₁ u ad₁ pk (frame₁ u) op.advice pub lib₁ p.bits init bank) ∧
        ret.val.1.flatMap TeamRAM.Event.choices=List.ofFn g ∧ traceCost ret.val.1≤(nativeTime u) ∧
        PublishedPin concreteTask dir₁ (netAt[values,h]) (cellsAt[values,h]) (edgesAt[values,h]) portsAt (hostsAt[values,h])
          livePorts initial₁ u ad₁ pk origin₁ (selectedTask).p.privateGap (frame₁ u) p.bits pf pub lib₁ g
          (node.pins g).val.2.1 (node.pins g).val.2.2 ret.val.2.1 ret.val.2.2
          (node.used+traceCost (node.pins g).val.1) (traceCost ret.val.1) ∧
        cal.frozenPacketImage grid qpos position chart reader chargeFit values h (readings ret.val.2.2)

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 11000 in
/-- Execute a positive boot and its chosen pin through geometry and directory
publication, with the native operands and clock of this calendar. -/
theorem SignedCalendarAt.frozenSite_publishedAt
    (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1))
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (h : (packHistory (seed₁ values) (plan₁).compiled.machine.epoch T₁).Index)
    (p : headers₁) (pin : Fin pins₁ → Bool) (wire : HeaderExterior layout₁ p.bits) (u : Fin (R₁+1))
    (node : BootedPinStart SparseExterior.driver wired₁ (physical₁).publicWords registers₁ address₁ pin wire.val u)
    (g : Fin node.start.guessWidth → Bool) (encoded : ((code₁ values) h).val = p.profile) :
    cal.PublishedSiteAt grid qpos position chart reader chargeFit values h p pin wire u node g := by
  unfold PublishedSiteAt
  intro fs pub bank init pk op
  let oldOp := reader.siteOperandsWith prog₁ program₁ ordinary₁ loc₁ (geo₁).fits (layout₁).header u
  have opEq : oldOp=op := reader.siteOperands_arenaWith prog₁ program₁ ordinary₁ (geo₁).fits
    (fun u => (placed₁ u).valuation) (fun u => (placed₁ u).entry) (fun u => (placed₁ u).totals)
    (fun u => fields₁ u) layout₁ u
  have paths₀ := cal.frozenSites_canonical_paths grid qpos position chart reader chargeFit values h p encoded wire u pin lib₁ bank
  change ∃ pf : Pins.ProcessorFields op.layout,
    HEq pf ((wired₁).processorFields u pin wire.val oldOp.layout.ibase oldOp.layout.hbase oldOp.layout.starbase) ∧
    ProfilePaths (withStartup pinGeometry) oldOp.layout.guessWidth pub lib₁ bank
      (processorMemory ((wired₁).processorFields u pin wire.val oldOp.layout.ibase oldOp.layout.hbase oldOp.layout.starbase) w₁)
      True (jointBudget pk.bits.length w₁+((wired₁).transferFrame u (layout₁).header oldOp.broadcastBase).readTicks+2+
        ((pinSetup.slots+17*oldOp.layout.count+1)+GeometryAdviceRate.ticks ceiling₁ cap₁ (located₁).outputs w₁ w₁))
      origin₁ (nativeTableWords table₁ ((code₁ values) h).val)
      (BootResidence (F:=pf) initial₁ u ad₁ pk ((wired₁).transferFrame u (layout₁).header oldOp.broadcastBase) oldOp.advice
        pub lib₁ p.bits _ bank) at paths₀
  rw [opEq] at paths₀
  let pf := paths₀.choose
  have fields := paths₀.choose_spec.1
  have paths := paths₀.choose_spec.2
  let size := (cal.frozenPacketInputs grid position grid.sites_pos).2.1
  let ownersFit := Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self (Fintype.card (Cube D → Deck
    (EnrichedOuter.depth S (d₁+1) T₁+1)))) size.2.2.2.2.1)
  have image (ret : Returns (withStartup pinGeometry) pub lib₁ bank init) :=
    cal.frozenSites_publication_image grid qpos position chart reader chargeFit values h paths ret
  have early := cal.frozenEarlyTask grid qpos position chart reader chargeFit
  have bounds := cal.frozenPublicationRoom grid qpos position chart reader chargeFit routing
  have operands := cal.frozenSites_publication_operands grid qpos position chart reader chargeFit u bounds.1
  have pubEq := operands.1
  have installed := operands.2.1
  have opFit := operands.2.2
  have loads := cal.frozenSites_native_publish_cells grid qpos position chart reader chargeFit values h
  have spec := cal.frozenSites_publish_space grid qpos position chart reader chargeFit routing
  let old := signedBudgetWords w₁ outside₁
  let raw := SignedTaskArena.rawAddress initial₁ (selectedTask).cube.header.profile (selectedTask).cube.n (selectedTask).cube.header.d (selectedTask).cube.header.cap
  let st := (selectedTask).cube.cellStride
  have space := (cal.frozenPacketOperandsFor grid qpos position chart reader chargeFit values h).down.1
  have publish := (plan₁).frozen_profile_publication (clock:=nativeTime u)
    (words:=nativeTableWords table₁ ((code₁ values) h).val) tape₁ order₁ position cal.frozenWitness tag₁ sites₁ edges₁ ports₁
    values x₁ wr₁ hm (fun t i z => ((RowTrace.seedNumber S (d₁+1) t i) z).val) (fun j => cube.scalarNumber paid (.inl j)) widths₁ slots₁ fit₁
    wired₁ grid.count owners₁ size.2.2.2.2.2 ownersFit grid.block_pos (grid.block_le.trans_eq grid.link_eq)
    grid.source_bounds.1 size.2.2.2.1 grid.source_bounds.2 cal.seed.choose_spec.choose_spec.2.2.2.1 h selectedTask
    description node initial₁ u ad₁ pk p.bits pf op.advice ((ordinary₁).publicWords u) old origin₁
    (selectedTask).p.privateGap st raw u.val w₁ fresh₁ cap₁ (table₁).size (located₁).outputs w₁
    ((initial₁).literal/4) stripe₁ g grid.sites_pos
  have headerSize : p.bits.length=(initial₁).header := p.bits_length.trans (cal.frozenLayout_fields chart reader chargeFit).1.symm
  let publicAt (t : SignedTaskArena.Layout) := op.bank (core (withDemandBase
      (t.routeBank (initial₁).frame ((ordinary₁).publicWords u)) (initial₁).next) origin₁ t.cube.cables t.cube.cells)
  let fieldsAt (t : SignedTaskArena.Layout) (d : Directory.Layout) := signedProfileExtension t old d origin₁ t.cube.cables
    t.cube.cells raw u.val w₁ fresh₁ cap₁ (table₁).size (located₁).outputs w₁ ((initial₁).literal/4) stripe₁
  have dirs : directory₁=dir₁ := (cal.frozenSourceRoom grid qpos position chart reader chargeFit).1
  have stored := installed.trans (congrArg₂ fieldsAt early.symm dirs)
  have regs := pubEq.trans (congrArg publicAt early.symm)
  have widthsAgree : op.layout.guessWidth = node.start.guessWidth :=
    (show op.layout.guessWidth = (if u.val = 0 then pins₁ else 0) from rfl).trans
      (show (if u.val = 0 then pins₁ else 0) = node.start.guessWidth from rfl)
  have pathsOnPin := profileAtGuessWidth widthsAgree paths
  have result := publish space pathsOnPin (fun ret => ⟨cal.frozenSites_native_image grid qpos position chart reader chargeFit values h paths ret,
    (image ret).2⟩) regs stored opFit spec.stop
    (Nat.one_lt_two_pow ((grid.word_eq.symm ▸ Nat.pow_pos grid.log_pos : 0<w₁)).ne')
    size.2.2.2.1 le_rfl
    Fintype.card_pos spec.cells spec.span spec.rawRoom rfl rfl (congrArg Directory.Layout.literal dirs).symm rfl bounds.2.2.2.2.2.2.1
    bounds.2.2.2.2.2.2.2.1 bounds.2.2.2.2.2.2.2.2.1 bounds.2.2.2.2.2.2.2.2.2.1
    loads.1 loads.2 spec.ctl spec.wordRoom rfl headerSize rfl
  let ret := result.choose
  have returned := result.choose_spec
  have spelling := returned.1
  have cost := returned.2.1
  have published := returned.2.2.2.2
  -- The writer uses native block attachments. The semantic history retains the same hosts.
  let before := (Shortening.Adaptive.flattenPack T₁ (stageAt[values,h]).pack).layout
  let attached := GridHosts.attachedHosts wired₁ Fintype.card_pos grid.count before
  let after (host : type_of% attached) : Prop :=
    PublishedPin concreteTask dir₁ (FieldExport.finalLayout params₁ host) (cellsAt[values,h]) (edgesAt[values,h])
      portsAt (hostsAt[values,h]) livePorts initial₁ u ad₁ pk origin₁ (selectedTask).p.privateGap (frame₁ u) p.bits
      pf pub lib₁ g (node.pins g).val.2.1 (node.pins g).val.2.2 ret.val.2.1 ret.val.2.2
      (node.used+traceCost (node.pins g).val.1) (traceCost ret.val.1)
  have retained := (congrArg after (cal.frozenSites_publication_hosts grid qpos position chart reader chargeFit values h)).mp
    (show after attached from published)
  exact ⟨pf,ret,fields,paths,spelling,cost,retained,(image ret).1⟩

set_option maxHeartbeats 10000000 in
/-- Every pin guess runs on the actual positive boot selected on this exterior. -/
theorem SignedCalendarAt.frozenSites_published_pin
    (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1))
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (h : (packHistory (seed₁ values) (plan₁).compiled.machine.epoch T₁).Index)
    (p : headers₁) (encoded : ((code₁ values) h).val = p.profile)
    (fixed : Routing.Block (R₁+1)) (pin : Fin pins₁ → Bool) (wire : HeaderExterior layout₁ p.bits) :
    let chosen := cal.frozenSites_boots grid qpos position chart reader chargeFit fixed
    ∃ positive : PositiveExterior wired₁ address₁ pin w₁ wire.val, ∀ u,
      let node := chosen.2.choose pin ⟨wire.val,positive⟩ u
      ∀ g : Fin node.start.guessWidth → Bool,
      cal.PublishedSiteAt grid qpos position chart reader chargeFit values h p pin wire u node g := by
  intro chosen
  have hw : 0<w₁ := grid.word_eq.symm ▸ Nat.pow_pos grid.log_pos
  have positive := (positiveExterior_iff_fields wired₁ address₁ pin layout₁ fixed hw (fun _ => rfl)
    (fun u => ((physical₁).publicWords u 0).val) (fun u => (chosen.1 u).1.physical)
    (cal.frozenLayout_fields chart reader chargeFit).1 wire.val).mpr
    ⟨p,wire.property,fun other same => PositiveFields.bits_injective ((same fixed).symm.trans (wire.property fixed))⟩
  exact ⟨positive,fun u g => cal.frozenSite_publishedAt grid qpos position chart reader chargeFit routing values h p pin wire
    u (chosen.2.choose pin ⟨wire.val,positive⟩ u) g encoded⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end
