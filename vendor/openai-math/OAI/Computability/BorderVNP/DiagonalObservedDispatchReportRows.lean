-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.DiagonalCalendarIssuedCellDirectory
import OAI.Computability.BorderVNP.DiagonalChargedPostProjection
import OAI.Computability.BorderVNP.DiagonalCalendarPlannerTask
import OAI.Computability.BorderVNP.DiagonalSignedIssuedReportBodies
import OAI.Computability.BorderVNP.FragmentRowsSparseLaunch
import OAI.Computability.BorderVNP.DiagonalSelectedReachedPacket
import OAI.Computability.BorderVNP.DiagonalRegisteredWriterFacts
import OAI.Computability.BorderVNP.DiagonalRoutedProposalGeometry

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalCalendarPlannerReportCounts.lean
section

/-! # The original count fields on each planner receiving cell -/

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

set_option maxRecDepth 7000
set_option maxHeartbeats 1900000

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
open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round Cover
open EnrichedOuter

attribute [local instance] portFintype
local_atom "plan₁" => cal.seed.choose

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

local_atom "names₁" => (cal.frozenWitness).routedFine position
local_atom "sites₁" => (Fintype.equivFin (names₁).Site).toEmbedding
local_atom "edges₁" => (Fintype.equivFin (names₁).Edge).toEmbedding
local_atom "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local_atom "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local_atom "x₁" => fun _ : Unit => false
local notation3 (prettyPrint := false) "seed₁" v => (plan₁).frozenLeaf (tape₁) (order₁) position cal.frozenWitness tag₁
  sites₁ edges₁ ports₁ v x₁

open Packing.RoutingOutputs BottomReports CellPacketGeometry TerminalCells

open CellPacketGeometry.History.Native GridHosts CellEntries
open Packing.CellAddressCircuit Packing.CellAddresses Packing.CellAddressPhysical

local_atom "planner" => cal.frozenPlannerTask grid qpos position chart reader chargeFit
/-- Every real receiving cell publishes the complete original count-word
block using the planner's gadget count and actual hardware word width. -/
theorem SignedCalendarAt.frozenPlannerReportCounts
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (history : (packHistory (seed₁ values) (plan₁).compiled.machine.epoch T₁).Index)
    {ram : ℕ → ℕ}
    (marked : cal.frozenIssuedMarkers grid qpos position chart reader chargeFit values history ram) :
    let dir := cal.frozenIssuedDirectory grid qpos position chart reader chargeFit values history
    ∀ c : Fin (planner).cube.cells, ∃ start,
      dir.reports c.castSucc = DiagonalTallyCellReports.countFields start
        (planner).before.bound.gadgets (planner).before.bound.countWidth := by
  intro dir c
  exact ⟨_,(cal.frozenIssuedDirectory_returned grid qpos position chart reader chargeFit
    values history ram marked.1 c).1.2⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedIssuedReportBodies.lean
section

/-! # The selected report array supplies the original bodies of its team's sparse calls -/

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
set_option maxHeartbeats 9000000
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
local_atom "packed" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap q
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
local_atom "home" => fun j : Fin (deliveries).entries => (B).cell (original j)
local_atom "charges" => placedSize net (B).programs
local_atom "supply" =>
  fun c : ℕ => suppliedSize net (fun v => ((B).cell v).val) c
local_atom "wire" => fun c : ℕ =>
  guessedSize net (fun v => ((B).cell v).val) c+siteSize net (fun v => ((B).cell v).val) c charges
local_atom "sourceSlot" => fun j : Fin (deliveries).entries =>
  (arena).cellBank+(home j).val*(arena).cellStride+
    (RoutingOutputs.NativeDemands.destination net cell edge port deliveries original live gap (.inl j)).2
local_atom "boxStart" => fun j : Fin (deliveries).entries =>
  siteBase net (B).cell (home j) (B).siteID charges (Subtype.mk (original j) rfl)
local_atom "bundleIdx" => descriptionOrder (leaf).val.pack ((fan S)^T) tiles (deliveries).entries rfl order
local_atom "ch" => (groupedGridRows G₀ axes d order position copies).edge
local_atom "gp" => (Equiv.refl (Fin tiles)).toEmbedding
local_atom "bundle" => fun j : Fin (deliveries).entries =>
  W.seedUseBundle position code sites edges ports ch gp ((bundleIdx j).2) (sourceSlot j) (boxStart j) copies (fun _ => false)


local_atom "received" =>
  plan.signedReceivedRows p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits frame origin
local_atom "bottom" =>
  plan.signedCellBundles p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits
local_atom "coreBundle" =>
  plan.signedReportCoreBundles p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits
local_atom "body" => fun j : Fin (deliveries).entries =>
  W.seedStored position code sites edges ports ch gp (bundleIdx j).2

open BurstRAM CellDispatch CompactMachine SparseExterior CellMacro.Generator
open Site.Programs
local_atom "keyN" => fun v => ((B).cell v).val
local_atom "progs" => fun v => ((B).programs v).program




open CellPacketGeometry CellPacketGeometry.SiteWords CellPacketGeometry.History CellPacketGeometry.History.Native


open FiniteEvaluator FragmentRows TypedTaskBuilder Evaluator.ScheduleClock SignedTaskArena
open CellSparse CellSparse.Packet CellSparse.Packet.Source CellPacket CellPacket.Supplement

set_option maxHeartbeats 8500000 in
/-- Normalize every true owned original-site operand at the literal report
return of the signed prefix. The original selector restricts the real report
bundle inventory, whose private bytes were supplied by the host scatter.
No report is requested from another team. -/
theorem issuedReportBodiesAt (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (u : Fin (R+1))
    {pub : Arg → Word rw} {mac : TeamOpcode.Macros rw 8} {regs : RoutingISA.Bank rw} {initial : Memory rw}
    (V : Evaluator.SignedPrep.Visits (task).id pub mac regs initial) (H : OpenSuffix.Inputs)
    (ready : OpenSuffix.Ready H (pub 0).val (readings V.owned.val.2.2) rw)
    (placed : OpenSuffix.Placement H (task).cube (task).before (pub 0).val (readings V.owned.val.2.2))
    (first : (pub 0).val+112≤(task).cube.header.header)
    {hdr : ℕ} (width : (charts u).fieldWidth=hdr)
    {offsets ctl liveBase portCount : ℕ} {axis : Fin ((task).cube.n+1)} {cursor : ReportCursor}
    (alloc : ReportAllocation (task).before (task).after ((task).cube.cellWriter (pub 0).val ctl axis)
      (charts u) ((received v).cells u) cursor)
    (seed : PreparedReportInput pub V.controls.val.2.2 ((received v).cells u) cursor (deliveries).description)
    (intervals : SiteIntervals ((received v).cells u) (deliveries).description (arena).cellStride)
    (fromHost : ∀ j : Fin (deliveries).entries,
      (∃ c∈(received v).cells u, c.number=(home j).val) →
      (bundle j).delivered (charts u) (deliveries).description (OpenSuffix.hostImage (pub 0).val (readings V.owned.val.2.2)) ∧
      (bundle j).SiteRoom (charts u) rw (deliveries).description)
    {tags : ℕ} (directory : SiteWords.Directory (Fin tags) (Fin (deliveries).entries) (cells+1))
    (originals : ∀ c : Fin cells, ∀ j, Sum.inr j∈directory.cellBoxes c.castSucc → home j=c)
    {f : FragmentRows.Layout} {fits : f.Fits rw (readings V.reports.val.2.2)} {cellCount : (task).fragments.cells=f.cells}
    (emission : SparseEmission (task) f V.reports.val.2.2 fits cellCount) :
    let scan := (task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount
    let raw := readings emission.output
    scan.before raw scan.cells=((received v).cells u).length →
    (∀ i : Fin ((received v).cells u).length, (((received v).cells u).get i).number=globalCell scan.toLayout raw i.val) →
    ∀ c : Fin cells, scan.owner raw c.val=scan.team → ∀ j, Sum.inr j∈directory.cellBoxes c.castSucc →
      Delivered (description:=(deliveries).description) (readings V.reports.val.2.2) ((sourceSlot) j) hdr (body j) := by
  intro scan raw countAt numberAt c localRow j selected
  have batches := plan.signedReceivedRows_bundles p fit W position code sites edges ports table words good seeds free
    count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v u
  have result := (received v).reported_originals (a:=task) u scan raw rfl countAt numberAt home bundle batches directory originals
    H ready placed first V.controls alloc seed V.reports intervals fromHost c localRow j selected
  rw [←width]
  exact result

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedBareReportBodies.lean
section

/-! # Original signed source bodies before the residual argument program -/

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
set_option maxHeartbeats 9000000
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
local_atom "packed" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap q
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
local_atom "home" => fun j : Fin (deliveries).entries => (B).cell (original j)
local_atom "charges" => placedSize net (B).programs
local_atom "supply" =>
  fun c : ℕ => suppliedSize net (fun v => ((B).cell v).val) c
local_atom "wire" => fun c : ℕ =>
  guessedSize net (fun v => ((B).cell v).val) c+siteSize net (fun v => ((B).cell v).val) c charges
local_atom "sourceSlot" => fun j : Fin (deliveries).entries =>
  (arena).cellBank+(home j).val*(arena).cellStride+
    (RoutingOutputs.NativeDemands.destination net cell edge port deliveries original live gap (.inl j)).2
local_atom "boxStart" => fun j : Fin (deliveries).entries =>
  siteBase net (B).cell (home j) (B).siteID charges (Subtype.mk (original j) rfl)
local_atom "bundleIdx" => descriptionOrder (leaf).val.pack ((fan S)^T) tiles (deliveries).entries rfl order
local_atom "ch" => (groupedGridRows G₀ axes d order position copies).edge
local_atom "gp" => (Equiv.refl (Fin tiles)).toEmbedding
local_atom "bundle" => fun j : Fin (deliveries).entries =>
  W.seedUseBundle position code sites edges ports ch gp ((bundleIdx j).2) (sourceSlot j) (boxStart j) copies (fun _ => false)


local_atom "received" =>
  plan.signedReceivedRows p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits frame origin
local_atom "bottom" =>
  plan.signedCellBundles p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits
local_atom "coreBundle" =>
  plan.signedReportCoreBundles p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits
local_atom "body" => fun j : Fin (deliveries).entries =>
  W.seedStored position code sites edges ports ch gp (bundleIdx j).2

open BurstRAM CellDispatch CompactMachine SparseExterior CellMacro.Generator
open Site.Programs
local_atom "keyN" => fun v => ((B).cell v).val
local_atom "progs" => fun v => ((B).programs v).program




open CellPacketGeometry CellPacketGeometry.SiteWords CellPacketGeometry.History CellPacketGeometry.History.Native


open FiniteEvaluator FragmentRows TypedTaskBuilder Evaluator.ScheduleClock SignedTaskArena
open CellSparse CellSparse.Packet CellSparse.Packet.Source CellPacket CellPacket.Supplement

set_option maxHeartbeats 8500000 in
/-- Obtain the selected report's true original verifier bodies from just the
returning owned memory, its completed control scan and the report choice.
The same source is available before creating a continuation for the private
arguments in the inverse report correspondence. -/
theorem issuedBareReportBodiesAt (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (u : Fin (R+1))
    {pub : Arg → Word rw} {mac : TeamOpcode.Macros rw 8} {regs : RoutingISA.Bank rw} {ownedMem : Memory rw}
    (H : OpenSuffix.Inputs) (opened : Evaluator.Returns Evaluator.SignedPrep.controls pub mac regs ownedMem)
    (report : Evaluator.Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    (ready : OpenSuffix.Ready H (pub 0).val (readings ownedMem) rw)
    (placed : OpenSuffix.Placement H (task).cube (task).before (pub 0).val (readings ownedMem))
    (first : (pub 0).val+112≤(task).cube.header.header)
    {hdr : ℕ} (width : (charts u).fieldWidth=hdr)
    {offsets ctl liveBase portCount : ℕ} {axis : Fin ((task).cube.n+1)} {cursor : ReportCursor}
    (alloc : ReportAllocation (task).before (task).after ((task).cube.cellWriter (pub 0).val ctl axis)
      (charts u) ((received v).cells u) cursor)
    (seed : PreparedReportInput pub opened.val.2.2 ((received v).cells u) cursor (deliveries).description)
    (intervals : SiteIntervals ((received v).cells u) (deliveries).description (arena).cellStride)
    (fromHost : ∀ j : Fin (deliveries).entries,
      (∃ c∈(received v).cells u, c.number=(home j).val) →
      (bundle j).delivered (charts u) (deliveries).description (OpenSuffix.hostImage (pub 0).val (readings ownedMem)) ∧
      (bundle j).SiteRoom (charts u) rw (deliveries).description)
    {tags : ℕ} (directory : SiteWords.Directory (Fin tags) (Fin (deliveries).entries) (cells+1))
    (originals : ∀ c : Fin cells, ∀ j, Sum.inr j∈directory.cellBoxes c.castSucc → home j=c)
    {f : FragmentRows.Layout} {fits : f.Fits rw (readings report.val.2.2)} {cellCount : (task).fragments.cells=f.cells}
    (emission : SparseEmission (task) f report.val.2.2 fits cellCount) :
    let scan := (task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount
    let raw := readings emission.output
    scan.before raw scan.cells=((received v).cells u).length →
    (∀ i : Fin ((received v).cells u).length, (((received v).cells u).get i).number=globalCell scan.toLayout raw i.val) →
    ∀ c : Fin cells, scan.owner raw c.val=scan.team → ∀ j, Sum.inr j∈directory.cellBoxes c.castSucc →
      Delivered (description:=(deliveries).description) (readings report.val.2.2) ((sourceSlot) j) hdr (body j) := by
  intro scan raw countAt numberAt c localRow j selected
  have batches := plan.signedReceivedRows_bundles p fit W position code sites edges ports table words good seeds free
    count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v u
  have result := (received v).reported_originals (a:=task) u scan raw rfl countAt numberAt home bundle batches directory originals
    H ready placed first opened alloc seed report intervals fromHost c localRow j selected
  rw [←width]
  exact result

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReturnedBankDispatch.lean
section

/-! # The visited native report rows before and after the actual bank assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM ScheduleClock SignedTaskArena DiagonalTallyAllocation DiagonalTallyCellReports
open DiagonalTallyCellReports.ReportDirectory FiniteEvaluator FragmentRows TeamContraction
open BorderVNP.Cube Packing.RoutingOutputs Packing.BottomReports

variable {R bundles ports bits w : ℕ} (a : SignedTaskArena.Layout) (u : Fin (R+1)) (address : ℕ)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {regs : Bank w} {memory : Memory w}
    (V : SignedPrep.Visits a.id pub mac regs memory)
    (host : Fin bundles → Fin a.cube.cells) (hdr : Fin bundles → BundleHeader)
    (body originalBody : Fin bundles → List CellSparse.Factor) (bank : Fin bundles → ℕ → Bool)
    (digits : ℕ → Fin a.p.report.gadgets → Fin a.p.report.countWidth → Bool)
    (coord : Fin (a.cube.n+1)) (description : ℕ)

set_option quotPrecheck false
local_atom "payload" => fun j => physicalBundle (hdr j) (body j) (originalBody j) (bank j)
local_atom "unfilled" => fun j => physicalBundle (hdr j) (body j) (originalBody j) (fun _ => false)
local_atom "frame" => (pub 0).val
local_atom "tbl" => bases address a.cube.cables a.cube.cells bundles
local_atom "ctl" => controlsBase address a.cube.cables a.cube.cells bundles ports
local_atom "directory" => a.bundleLayout frame ctl bundles
local_atom "rows" => a.controlRows u.val frame (tbl).ends ctl (tbl).livePairs ports
local_atom "layout₀" => reportLayout a.before a.after frame ctl a.p.parameters a.p.siteWidth a.p.bodyCap a.cube.stop
local_atom "prog" => a.openInputs u.val frame (tbl).ends ctl (tbl).livePairs ports bundles bits host (ReportBundle.header ∘ payload)
local_atom "owned" => readings V.owned.val.2.2
local_atom "control" => V.controls.val.2.2
local_atom "middle" => grouped directory host payload (OpenSuffix.hostImage frame owned)
local_atom "restored" => directoryCells directory rows layout₀ host payload middle digits
local_atom "unfilledRows" => directoryCells directory rows layout₀ host unfilled
  (grouped directory host unfilled (OpenSuffix.hostImage frame owned)) (fun _ _ _ => false)
local_atom "f" => FragmentRows.Layout.fromFrame frame (readings V.reports.val.2.2)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6000 in
/-- On the original control-return memory, the independently prepared
unfilled directory supplies both seeds and both allocations for the returned
bank. The actual emitter and chronological submitted rows stay fixed. -/
theorem Visits.reportsAtReturnedBank {prof initial written : ℕ → ℕ} {supplied : Fin a.cube.cells → ℕ}
    (entry : NativeEntry a.cube frame ctl coord R prof initial written)
    (frames : FrozenControlEntry a prog frame frame ctl (tbl).ends w supplied written owned)
    (room : a.OpenRoom frame (tbl).ends ctl (tbl).livePairs ports bundles (2^bits) w)
    (prepared : PreparedReportInput pub control unfilledRows a.after.reportCursor description ∧
      ReportAllocation a.before a.after (a.cube.cellWriter frame ctl coord) layout₀ unfilledRows a.after.reportCursor)
    (canonical : List (ReportCell layout₀)) (same : SameReportCells unfilledRows canonical)
    {fit : (f).Fits w (readings V.reports.val.2.2)} {cells : a.fragments.cells=(f).cells}
    (emitted : SparseEmission a f V.reports.val.2.2 fit cells) (ptr : readings V.reports.val.2.2 (frame+92)=ctl) :
    let after := readings emitted.output
    let base := fun c => a.cube.cellBank+c*a.cube.cellStride
    let sup := fun c => initial ((tbl).ends+2*a.cube.cables+c)
    let size := fun c => initial ((tbl).livePairs+2*ports+c)
    let selected := sourceCells layout₀ host payload u.val ((rows).owner after) base sup size digits
    let byCell := sourceCell layout₀ host payload base sup size digits
    let submitted := visitedReportRows rows after byCell
    PreparedReportInput pub control selected a.after.reportCursor description ∧
      ReportAllocation a.before a.after (a.cube.cellWriter frame ctl coord) layout₀ selected a.after.reportCursor ∧
      PreparedReportInput pub control canonical a.after.reportCursor description ∧
      ReportAllocation a.before a.after (a.cube.cellWriter frame ctl coord) layout₀ canonical a.after.reportCursor ∧
      a.before.tailWidths=(layout₀).tailWidths ∧
      seedExtras canonical a.after.reportCursor=seedExtras submitted a.after.reportCursor := by
  have saved (j : Fin bundles) : SameBundleSource (unfilled j) (payload j) :=
    physicalBundle_same_source (hdr j) (body j) (originalBody j) _ _
  have actual := returnedBank_same_reports directory rows layout₀ host (OpenSuffix.hostImage frame owned)
    unfilled payload (fun _ _ _ => false) digits saved
  have canonicalRows : SameReportCells restored canonical := by
    refine ⟨rfl,?_⟩
    exact (show eraseReportBits unfilledRows=eraseReportBits restored from actual.rows).symm.trans same.rows
  exact V.reportsAtDispatch a u address host payload digits coord description entry frames room
    (actual.source_seed prepared.1) (actual.source_allocation prepared.2) canonical canonicalRows emitted ptr

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalObservedDispatchReportRows.lean
section

/-! # The source chart and issued reports at the observed frame address -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM ScheduleClock SignedTaskArena DiagonalTallyAllocation DiagonalTallyCellReports
open DiagonalTallyCellReports.ReportDirectory FiniteEvaluator FragmentRows TeamContraction
open BorderVNP.Cube Packing.RoutingOutputs Packing.BottomReports

variable {R sites ports w : ℕ} (t : SignedTaskArena.Layout) (u : Fin (R+1))
    (address head : ℕ) (home : Fin sites → Fin t.cube.cells)
local_atom "tbl" => bases address t.cube.cables t.cube.cells sites
local_atom "ctrl" => controlsBase address t.cube.cables t.cube.cells sites ports
local_atom "chart" => reportLayout t.before t.after head ctrl
  t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local_atom "rows" => t.controlRows u.val head (tbl).ends ctrl (tbl).livePairs ports

/-- The issued row scan prepares its genuine assignment and its canonical
source in the original control memory. Its supplement agrees with the
submitted report traversal at the same physical emitter. -/
abbrev DispatchReportRows (pub : Arg → Word w) (control : Memory w) (payload : Fin sites → ReportBundle)
    (digits : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)
    (axis : Fin (t.cube.n+1)) (description : ℕ) (prior after : ℕ → ℕ) (canonical : List (ReportCell chart)) : Prop :=
  let base := fun c => t.cube.cellBank+c*t.cube.cellStride
  let sup := fun c => prior ((tbl).ends+2*t.cube.cables+c)
  let size := fun c => prior ((tbl).livePairs+2*ports+c)
  let selected := sourceCells chart home payload u.val ((rows).owner after) base sup size digits
  let submitted := visitedReportRows rows after (sourceCell chart home payload base sup size digits)
  PreparedReportInput pub control selected t.after.reportCursor description ∧
    ReportAllocation t.before t.after (t.cube.cellWriter head ctrl axis) chart selected t.after.reportCursor ∧
    PreparedReportInput pub control canonical t.after.reportCursor description ∧
    ReportAllocation t.before t.after (t.cube.cellWriter head ctrl axis) chart canonical t.after.reportCursor ∧
    t.before.tailWidths=(chart).tailWidths ∧ seedExtras canonical t.after.reportCursor=seedExtras submitted t.after.reportCursor

variable {bound : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {regs : Bank w} {memory : Memory w}
    (V : Visits t.id pub mac regs memory) (hdr : Fin sites → BundleHeader)
    (body original : Fin sites → List CellSparse.Factor) (bank : Fin sites → ℕ → Bool)
    (digits : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)
    (axis : Fin (t.cube.n+1)) (description : ℕ)

local_atom "payload" => fun j => physicalBundle (hdr j) (body j) (original j) (bank j)
local_atom "empty" => fun j => physicalBundle (hdr j) (body j) (original j) (fun _ => false)
local_atom "prog" =>
  t.openInputs u.val head (tbl).ends ctrl (tbl).livePairs ports sites bound home hdr
local_atom "group" => t.bundleLayout head ctrl sites
local_atom "owned" => readings V.owned.val.2.2
local_atom "originals" => directoryCells group rows chart home empty
  (grouped group home empty (OpenSuffix.hostImage head owned)) (fun _ _ _ => false)
local_atom "memory₀" => V.reports.val.2.2
local_atom "f" => FragmentRows.Layout.fromFrame (pub 0).val (readings memory₀)

set_option maxHeartbeats 1800000 in
/-- The true control entry identifies its original frame address with the
local program frame. This reindexes the entire six-part dispatch readback
together with the original source directory. -/
theorem Visits.reportsAtObservedFrame {prof initial written : ℕ → ℕ} {supplied : Fin t.cube.cells → ℕ}
    (entry : NativeEntry t.cube head ctrl axis R prof initial written)
    (opened : FrozenControlEntry t prog head (pub 0).val ctrl (tbl).ends w supplied written owned)
    (room : t.OpenRoom head (tbl).ends ctrl (tbl).livePairs ports sites (2^bound) w)
    (canonical : List (ReportCell chart))
    (prepared : (PreparedReportInput pub V.controls.val.2.2 originals t.after.reportCursor description ∧
      ReportAllocation t.before t.after (t.cube.cellWriter head ctrl axis) chart originals t.after.reportCursor) ∧
      SameReportCells originals canonical)
    {fit : (f).Fits w (readings memory₀)} {cells : t.fragments.cells=(f).cells}
    (emitted : SparseEmission t f memory₀ fit cells) (pointer : readings memory₀ ((pub 0).val+92)=ctrl) :
    DispatchReportRows t u (ports:=ports) address head home pub V.controls.val.2.2 payload digits axis description
      initial (readings emitted.output) canonical := by
  have atFrame := opened.frame
  subst head
  exact V.reportsAtReturnedBank t u address home hdr body original bank digits axis description entry opened room
    prepared.1 canonical prepared.2 emitted pointer

local_atom "resolvedRows" => directoryCells group rows chart home payload
  (grouped group home payload (OpenSuffix.hostImage head owned)) digits

set_option maxHeartbeats 1800000 in
/-- The pointwise report tests on a selected lookup already prepare its own
bundle bank. The observed frame transports that very list to the emitter. -/
theorem Visits.reportsAtMatchingFrame {prof initial written : ℕ → ℕ} {supplied : Fin t.cube.cells → ℕ}
    (entry : NativeEntry t.cube head ctrl axis R prof initial written)
    (opened : FrozenControlEntry t prog head (pub 0).val ctrl (tbl).ends w supplied written owned)
    (room : t.OpenRoom head (tbl).ends ctrl (tbl).livePairs ports sites (2^bound) w)
    (canonical : List (ReportCell chart))
    (prepared : (PreparedReportInput pub V.controls.val.2.2 resolvedRows t.after.reportCursor description ∧
      ReportAllocation t.before t.after (t.cube.cellWriter head ctrl axis) chart resolvedRows t.after.reportCursor) ∧
      SameReportCells resolvedRows canonical)
    {fit : (f).Fits w (readings memory₀)} {cells : t.fragments.cells=(f).cells}
    (emitted : SparseEmission t f memory₀ fit cells) (pointer : readings memory₀ ((pub 0).val+92)=ctrl) :
    DispatchReportRows t u (ports:=ports) address head home pub V.controls.val.2.2 payload digits axis description
      initial (readings emitted.output) canonical := by
  have atFrame := opened.frame
  subst head
  exact V.reportsAtDispatch t u address home payload digits axis description entry opened room
    prepared.1.1 prepared.1.2 canonical prepared.2 emitted pointer

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end
