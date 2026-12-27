-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.DiagonalOriginalOwnedLow
import OAI.Computability.BorderVNP.DiagonalBareTupleReportCut
import OAI.Computability.BorderVNP.DiagonalReturnedVisitTail
import OAI.Computability.BorderVNP.DiagonalCalendarTaskRoom
import OAI.Computability.BorderVNP.CubeScatterReturnedPadding
import OAI.Computability.BorderVNP.DiagonalSignedPublicationPins
import OAI.Computability.BorderVNP.DiagonalHostReportRectangles
import OAI.Computability.BorderVNP.FragmentTaskDirectoryFields
import OAI.Computability.BorderVNP.DiagonalPublishedFrontWindows
import OAI.Computability.BorderVNP.DiagonalCalendarPlannerTask
import OAI.Computability.BorderVNP.FragmentDirectoryReturn
import OAI.Computability.BorderVNP.DiagonalSupportedReaderClock
import OAI.Computability.BorderVNP.DiagonalPinnedIssuedReportFrame
import OAI.Computability.BorderVNP.FiniteEvaluatorSignedPublicEntries

set_option Elab.async true

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalDeployedPublishedSourceBanks.lean
section

/-! # Protected reader fields from the deployed positive site’s published pin -/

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

local_atom "tiles" => GridHosts.tileCount axes d
local_atom "capacity" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local_atom "desc" => seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget capacity)
local_atom "A₀" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local_atom "dir" => freeDirectory R r (StartupArena.literal A₀) link tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) desc
local_atom "gap" => 7*(Directory.Layout.candidates dir)
local_atom "fresh" => StartupArena.next A₀+gap
local_atom "origin" => Allocation.dest fresh reserve (Table.size t) o field
local_atom "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth rw (paid.Entry ⊕ ι))
local_atom "guesses" => Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
  (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
local_atom "ordinary" => SignedTaskArena.withOrdinary S (fun _ => task) A₀
  (fun _ => origin) (fun _ => 0) (fun _ => query) (fun _ => guesses) (fun _ => reader.gates)
local_atom "routed" => routingExtension (signedBudgetWords rw exteriorBudget)
  dir origin task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "places" u => reader.frozenTaskPlacement task A₀ u routed
local notation3 (prettyPrint := false) "pinned" u => CubeHeaderInstall.pinFields (places u).extension
  (Allocation.stop fresh reserve (Table.size t) o field rw) task.cube.header.d (task.cube.n+1)
  (task.cube.h*task.cube.b) task.cube.header.blocks reserve
  (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
local_atom "first" => freeStartWith physical r 32 64 rw (k+1)

open SignedTaskArena Routing RoutingISA.Evaluator JointHeader BorderVNP.Cube RoutingISA.CompactMachine

local_atom "geomOff" => StartupArena.literal A₀/4
local_atom "stripeWidth" => GeometryAdviceRate.stripeWidth
  (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
local_atom "geom" => Allocation.stripe fresh reserve (Table.size t) o field geomOff stripeWidth
local_atom "geometryBits" => fun _ : Fin (R+1) =>
  GeometryAdvice.serialized (GeometryAdvice.packet (w:=rw) fresh (Allocation.packed fresh reserve (Table.size t) o field rw)
    t (fun i => StartupArena.broadcastBase A₀+1+Fin.val i))
local_atom "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord) sites edges ports
  copies bundles (headerFactor*logWidth r (k+1))
local_atom "deployed" => reader.deployedFrozenSites physical P S fit W pos sites edges ports
  copies bundles headerFactor L t task exteriorBudget
local notation3 (prettyPrint := false) "extra" u => Allocation.fields (pinned u) fresh reserve (Table.size t) o field geomOff stripeWidth
local notation3 (prettyPrint := false) "payload" u => reader.packetAt (ReaderPlacement.inArena A₀
  (places u).valuation (places u).entry (places u).totals (extra u))
local_atom "signedRaw" => rawAddress A₀ task.cube.header.profile task.cube.n task.cube.header.d
  task.cube.header.cap

open Physical Scatter Scatter.Assignment TeamRows Diagonal.Layout DiagonalTallyPacketEmit

set_option maxHeartbeats 3400000
set_option maxRecDepth 8500

/-- Every original positive team's reached source has the boot's true reader
and subtotal header. The independently returned directory also supplies the
signed pointer array. All three observations use the stored publication of the
installed site and its actual protected low memory. -/
theorem ChosenReader.deployed_published_source_banks
    (fixed : Routing.Block (R+1)) (regions : JointRoom dir first a (signedBootStripe first) geom)
    (copiesFit : reader.packetBitCount ≤ r) (ceiling : (A₀).next < 2^rw) (hw : 0<rw)
    (teams : task.cube.teams=R+1) (teamFit : R+1<2^rw) (secondary : (A₀).next ≤ task.cube.header.header)
    (endFits : task.endAddress rw query guesses reader.gates < 2^rw) :
    let T := deployed
    let G := wiringWith physical P T indexWidth link (k+1) ec fit
    let off := adviceOffsetWith physical r 32 64 rw (k+1)
    let args := fun u => (A₀).unitAddresses off (payload u)
    let frame := fun u => G.transferFrame u (args u).header (args u).dst
    let loc := fun u => G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
    (∀ u, (args u).Fitted G u (payload u) (T.publicWords u) off ∧
      packetUnitBudget (args u).advice.count rw (frame u) (loc u) ≤ T.limit.val) →
    ∀ (pin : Fin indexWidth → Bool) (x : {z // PositiveExterior G args pin rw z})
      (B : (i : Fin (R+1)) → BootedPinStart SparseExterior.driver G T.publicWords T.registers args pin x.val i)
      (active : (i : Fin (R+1)) → (B i).start.Prefix task.id) (u : Fin (R+1))
      (p : PositiveFields task.cube.header.profile task.cube.n task.cube.header.d task.cube.header.cap
        task.cube.teams task.dim rw), p.bits=observed L x.val fixed →
      BootedPinStart.PublishedSourceReadback task B active u A₀ p origin
        (6+3*reader.gates+query) indexWidth := by
  intro T G off args frame loc ready pin x B active u p header
  have start := reader.deployed_boot_reader physical P S fit W pos sites edges ports copies bundles headerFactor L t task
    exteriorBudget fixed regions copiesFit ceiling hw teams teamFit secondary endFits ready pin x u (B u)
  have seed := (start.2.2.2 p header).1
  have size : (A₀).header=PositiveFields.width task.cube.header.profile task.cube.n task.cube.header.d
      task.cube.header.cap task.cube.teams task.dim rw :=
    (observed_length L x.val fixed).symm.trans ((congrArg List.length header).symm.trans p.bits_length)
  have positive : 0<L.header := by rw [show L.header=(A₀).header from rfl,size]; unfold PositiveFields.width; omega
  have bounds := reader.chosen_packet_pin_bounds physical P T fit (fun i => (places i).valuation)
    (fun i => (places i).entry) (fun i => (places i).totals) (fun i => extra i) L u positive copiesFit ceiling
  let op := reader.siteOperandsWith physical P ordinary (fun i => ReaderPlacement.inArena A₀
    (places i).valuation (places i).entry (places i).totals (extra i)) fit L.header u
  have fitsAll := reader.arena_fitsWith physical P ordinary fit (fun i => (places i).valuation)
    (fun i => (places i).entry) (fun i => (places i).totals) (fun i => extra i) L u positive copiesFit ceiling
  have atFrame : (T.publicWords u 0).val=(A₀).frame := op.frameBase_word ((ordinary).publicWords u) fitsAll.1
  have ge : (A₀).next≤origin := by unfold Allocation.dest Allocation.temp; omega
  intro wire₀ hdr₀ len₀ pub₀ op₀ regs₀ mem₀ who F sourceAt proto amount route owned
  exact BootedPinStart.publishedReadbackFromBoot task B active u A₀ p origin (6+3*reader.gates+query) indexWidth
    bounds.2.2.2.2.2.2 bounds.2.2.2.2.2.1 rfl rfl atFrame size seed ge secondary F sourceAt owned

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarPublishedBanks.lean
section

/-! # The published reader input on the actual calendar boot and supported prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.SignedTaskArena Routing JointHeader

/-- The original boot family recovers its published source on every team,
for every returning joint prefix and its actual observed header. -/
def PublishedReadbackFamily {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    {pin : Fin d → Bool} (task : SignedTaskArena.Layout)
    (boot : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
    (A : StartupArena) (L : WireLayout (R+1) r link) (fixed : Block (R+1)) (dest entries indices : ℕ) : Prop :=
  ∀ x (active : PinStart.JointPrefix task.id (fun u => (boot x u).start)) u
      (p : PositiveFields task.cube.header.profile task.cube.n task.cube.header.d task.cube.header.cap
        task.cube.teams task.dim w), p.bits=observed L x.val fixed →
      BootedPinStart.PublishedSourceReadback task (boot x) active u A p dest entries indices

end TeamContraction.ProcessorSlots.BootedPinStart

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
local_atom "task₁" => b.frozenSignedTask cube (l+1) l (size₁) header (initial₁)
  (dir₁) cap₁ ceiling₁ (located₁).outputs (w₁) (located₁).directories


local_atom "physical₁" => cal.frozenSites grid qpos position chart reader chargeFit
local_atom "program₁" => (withStartup (signedBody (cube.cubeID paid))).program
local_atom "wired₁" => wiringWith (prog₁) (program₁) physical₁ (pins₁) (ℓ₁) (l+1) ec₁ (geo₁).fits
local_atom "names₁" => (cal.frozenWitness).routedFine position
local_atom "sites₁" => (Fintype.equivFin (names₁).Site).toEmbedding
local_atom "edges₁" => (Fintype.equivFin (names₁).Edge).toEmbedding
local_atom "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local_atom "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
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


local_atom "ad₁" => adviceOffsetWith (prog₁) r₁ 32 64 w₁ (l+1)
local_atom "headers₁" => JointHeader.PositiveFields cap₁ (selectedTask).cube.n
  (selectedTask).cube.header.d (selectedTask).cube.header.cap (R₁+1) (selectedTask).dim (b.physical.tally (l+1))
local_atom "seedStrings" => (cal.frozenWitness).seedLiteralMatrix position tag₁ sites₁ edges₁ ports₁
  copies₁ ((fan S)^T₁) (header*logWidth (r₁) (l+1))


open TeamContraction.JointHeader

local_atom "address₁" => fun u : Fin (R₁+1) => (initial₁).unitAddresses ad₁ (packet₁ u)
local notation3 (prettyPrint := false) "frame₁" u => (wired₁).transferFrame u (layout₁).header (initial₁).broadcastBase
local_atom "first₁" => freeStartWith prog₁ r₁ 32 64 w₁ (l+1)
local_atom "stripeStart" => Allocation.stripe fresh₁ cap₁ (table₁).size (located₁).outputs w₁
  ((initial₁).literal/4) stripe₁
local_atom "bits₁" => GeometryAdvice.serialized (GeometryAdvice.packet (w:=w₁) fresh₁
  (Allocation.packed fresh₁ cap₁ (table₁).size (located₁).outputs w₁ w₁) table₁
  (fun i => (initial₁).broadcastBase+1+Fin.val i))
local_atom "raw₁" => SignedTaskArena.rawAddress initial₁ (selectedTask).cube.header.profile
  (selectedTask).cube.n (selectedTask).cube.header.d (selectedTask).cube.header.cap
local notation3 (prettyPrint := false) "full₁" u => signedProfileExtension selectedTask (signedBudgetWords w₁ outside₁)
  directory₁ origin₁ (selectedTask).cube.cables (selectedTask).cube.cells raw₁ (Fin.val u) w₁ fresh₁ cap₁
  (table₁).size (located₁).outputs w₁ ((initial₁).literal/4) stripe₁

local_atom "blank₁" => TimedProcessor.scaleData (signedProgram (cube.cubeID paid)).program
  (siteLibrary SparseExterior.driver) (fun _ : Fin 8 => some false) (geo₁) (fun _ _ => 0) (fun _ _ => 0)
  (fun _ _ => false) (fun _ _ _ => false)
local_atom "query₁" => Fintype.card (Board.Physical (pairedTableParameters (l+1) (size₁)) (budget₁+6) w₁
  (paid.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width))

private theorem startupTeams_word (area : StartupArena) {w : ℕ} (hp : 0<area.processors) (hl : 0<area.link)
    (fit : area.next<2^w) : area.teams<2^w := by
  have width : area.teams-1 ≤ area.stride :=
    (Nat.le_mul_of_pos_right _ hl).trans (Nat.le_add_left _ _)
  have start : area.stride ≤ area.frame := Nat.le_mul_of_pos_left _ hp
  dsimp only [StartupArena.next, StartupArena.hbase, StartupArena.ibase, StartupArena.broadcastBase, StartupArena.dense] at fit
  omega

/-- The frozen reference packet contains all signed routing, cube and scanner words
of the actual board at this team. -/
theorem SignedCalendarAt.frozenPublicationLiteral (u : Fin (R₁+1)) :
    (packet₁ u).extension=full₁ u := by
  exact signed_geometry_packet selectedTask (signedBudgetWords w₁ outside₁) directory₁ origin₁
    (selectedTask).cube.cables (selectedTask).cube.cells raw₁ u.val w₁ fresh₁ cap₁ (table₁).size (located₁).outputs
    w₁ ((initial₁).literal/4) stripe₁

/-- The pin layout in the original calendar boot is the layout used by the
native packet, including the offset of its reference strip. -/
theorem SignedCalendarAt.frozenPublicationPinLayout (u : Fin (R₁+1)) :
    ((initial₁).operands u ad₁ (packet₁ u)).layout =
      (wired₁).pinLayout u ((address₁ u).ibase) ((address₁ u).hbase) ((address₁ u).starbase) := rfl

/-- Protected words and pointers at the observed headers of the calendar's selected
boot family, for every simultaneous returning prefix. -/
def SignedCalendarAt.PublishedBanks (fixed : Routing.Block (R₁+1)) (live : Fin pins₁ → Bool) : Prop :=
    BootedPinStart.PublishedReadbackFamily selectedTask
      ((cal.frozenSites_boots grid qpos position chart reader chargeFit fixed).2.choose live)
      initial₁ layout₁ fixed origin₁ (6+3*reader.gates+query₁) pins₁

set_option maxRecDepth 10000 in
set_option maxHeartbeats 9200000 in
/-- At the original issued prefix, the calendar publication's source recovers
both protected banks and the installed extended pointer array. The decoded
header is the one recorded on the original exterior. -/
theorem SignedCalendarAt.frozenPublishedReadback (fixed : Routing.Block (R₁+1)) (live : Fin pins₁ → Bool) :
    cal.PublishedBanks grid qpos position chart reader chargeFit fixed live := by
  let chosen := cal.frozenSites_boots grid qpos position chart reader chargeFit fixed
  intro x active u p same wire₀ hdr₀ len₀ pub₀ op₀ regs₀ mem₀ who sourceFrame site proto amount route owned
  have bounds := cal.frozenBootBounds grid qpos position chart reader chargeFit
  have room := cal.frozenTask_room grid qpos position chart reader chargeFit
  have count : R₁+1<2^w₁ := startupTeams_word (initial₁) (by
    change 0<r₁
    exact stretch_one b.ρ (l+1)) (grid.block_pos.trans_le (grid.block_le.trans_eq grid.link_eq)) bounds.2.2.1
  exact reader.deployed_published_source_banks (R:=R₁) (r:=r₁) (rw:=w₁) (pinWidth:=budget₁+6)
    (s:=size₁) (k:=l) (ec:=ec₁) («a»:=a₁) (link:=ℓ₁) («axes»:=axes) (d:=d₁) (gridOrder:=order₁)
    prog₁ program₁ blank₁ (geo₁).fits cal.frozenWitness position sites₁ edges₁ ports₁
    copies₁ ((fan S)^T₁) header layout₁ table₁ selectedTask outside₁ fixed
    bounds.1 bounds.2.1 bounds.2.2.1 bounds.2.2.2.1 rfl count room.2.2.1 room.2.1
    (fun i => ⟨(chosen.1 i).1,cal.frozenPacketClock grid qpos position chart reader chargeFit i⟩)
    live x (chosen.2.choose live x) active u p same sourceFrame site owned

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSourceReadbackAt.lean
section

/-! # Apply a retained publication at one native prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.SignedTaskArena Routing JointHeader

/-- Read the protected source banks on the actual prefix with the observed header. -/
theorem PublishedReadbackFamily.readAt {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    {pin : Fin d → Bool} (task : SignedTaskArena.Layout)
    (boot : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
    {A : StartupArena} {L : WireLayout (R+1) r link} {fixed : Block (R+1)} {dest entries indices : ℕ}
    (read : PublishedReadbackFamily task boot A L fixed dest entries indices)
    (x : {ext // PositiveExterior G args pin w ext})
    (active : PinStart.JointPrefix task.id (fun u => (boot x u).start)) (u : Fin (R+1))
    (p : PositiveFields task.cube.header.profile task.cube.n task.cube.header.d task.cube.header.cap
      task.cube.teams task.dim w) (same : p.bits=observed L x.val fixed) :
    BootedPinStart.PublishedSourceReadback task (boot x) active u A p dest entries indices := by
  intro wire₀ hdr₀ len₀ pub₀ op₀ regs₀ mem₀ who sourceFrame site proto amount route owned
  exact read x active u p same sourceFrame site owned

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedRawWriterInput.lean
section

/-! # The raw schedule input of the signed seven-word publisher -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.LabelIndex
open RoutingISA RoutingISA.Evaluator RoutingISA.LocalRow CubeHeaderInstall TeamContraction JointHeader ProcessorSlots VPVNP.BurstRAM
open scoped Classical

set_option maxRecDepth 5500
set_option maxHeartbeats 2400000

variable {w dim s p depth k b d : ℕ} (task : SignedTaskArena.Layout) (dir : Directory.Layout)
  (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (other : Arg → Word w)
  (old : Fin 81 → Word w) (raw team subtotal fresh gates outputs width off ell origin gap : ℕ)
  (profile : List Bool) (claims : List (List Bool)) (pad : ℕ)
  (word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
  (R X : ℕ) (start mid : Memory w)
  {P : Type} [Fintype P] {bits : P → ℕ} (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells)
  (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
  {σ : Type*} [Fintype σ] (F : Fields s task.cube.cables p task.cube.cells depth k b σ) {x : σ → Bool}
  (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
  {ad : AdviceLayout} {f : BroadcastFrame} {z : Bank w} {saved : Memory w} (guess : ℕ → Bool)

local_atom "ar" => SignedTaskArena.Layout.cube task
local_atom "B" => a.operands u slot packet
local_atom "pub" => (B).bank (core (withDemandBase (task.routeBank a.frame other) a.next)
  origin (ar).cables (ar).cells)
local_atom "control" => controlsBase origin (ar).cables (ar).cells dir.entries (dir.teams*dir.sites)
local_atom "loc" => privateLayout a.frame origin (ar).cables (ar).cells dir.entries dir.description gap
local_atom "tabs" => bases origin (ar).cables (ar).cells dir.entries
local_atom "pp" => Directory.ISA.placement (readings mid) (loc).raw
local_atom "lp" => Directory.ISA.placement (readings mid) (tabs).livePairs
local_atom "prev" => routingExtension (task.extension raw team subtotal old) dir origin (ar).cables (ar).cells
local_atom "ext" => signedProfileExtension task old dir origin (ar).cables (ar).cells raw team subtotal
  fresh profile.length gates outputs width off ell
local_atom "copy" => padded (spelling (profile++DeclarationBits.spelling word) claims) pad
local_atom "result" => Directory.ISA.publish mid a.frame a.next (dir.directory pp lp)

/-- The actual signed boot, geometry, scalar controls and attained directory
supply the raw guard on any header declaration. No execution of the group
scheduler is needed to obtain its input. -/
theorem signed_raw_writer_input
    (net : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k≤b) (hb : b≤w) (positive : 0<(ar).cells)
    (liveWidth : ∀ q, bits (live q)=dir.block) (bounds : dir.DestinationBounds) (fields : 0<dir.fields)
    (tail : dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2))
    {I : Type*} [Fintype I] {host : I → Fin (ar).cells} {id : I ↪ ℕ} {size : I → ℕ}
    (writer : SlottedWriter ar dir pp lp (B).layout pub mid a.next host id size)
    {field : Pins.ProcessorFields (B).layout}
    (boot : BootHeaderState field f ad packet pub copy z saved)
    (resident : ∀ j<a.next, start j=Pins.preparedMemory (B).layout guess saved (B).layout.count j)
    (installed : packet.extension=ext) (dst : f.dst=a.broadcastBase) (len : (copy).length=a.header)
    (after : BootPins pub f packet.extension copy result) (operands : (B).Fits w)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings start))
    (gapControl : ∀ i : Fin 28, readings start (control+i.val)=task.controls i.val)
    (placed : (loc).Image (readings start) dir.entries (readings mid)) (fit : (loc).Fits w (readings start))
    (span : a.next+7*dir.candidates≤origin) (controlLo : control+28≤(ar).header.header)
    (dimension : dir.teams=(B).layout.teams ∧ dir.processors=(B).layout.processors ∧
      dir.literal=(B).layout.literal ∧ dir.link=(B).layout.link)
    (room : Directory.ISA.wordBound (Directory.ISA.placementBound dir (tabs).privatePairs (tabs).livePairs (ar).cellStride)<2^w)
    (sh : (ar).header=geometryInputs fresh profile.length gates outputs width w (ar).header.d (ar).n (ar).header.blocks (ar).b (ar).h (ar).s)
    (two : 2≤(ar).header.d) (replay : (ar).ReplayRoom w a.frame)
    (count : f.teams=R+1) (teams : (ar).teams=R+1) (budget : (prev 0).val=X)
    (million : 1000000<2^w) (scaled : 1000000*X*(R+1)<2^w)
    (proc : 0<dir.processors)
    (rawSpace : 1000000*((ar).stop+3*dir.teams*(dir.processors*dir.literal))+2*(ar).stop<2^w)
    {α ξ : ℝ} {n link : ℕ} (route : Diagonal.RouteTableInputs ar dir α ξ n w a.frame link)
    (envelope : LabelIndex.wordEnvelope (ar).alphabet (Diagonal.ExternalSew.intercellWidth N cell+
      dir.teams*((dir.fields+1)*(dir.processors*dir.literal))) < 2^w) :
    SignedPrep.PinnedRawInput («ar» := ar) (D:=dir) («pp» := pp) («lp» := lp) («pub» := pub) (slotted:=mid) (base:=a.next)
      f prev fresh gates outputs width off ell control profile claims pad word R X := by
  have base : (pub 0).val=a.frame := (B).frameBase_word _ operands
  have before := signed_profile_pins a u slot packet guess base boot resident dst len
  have low : a.frame+112 ≤ a.broadcastBase := by unfold StartupArena.broadcastBase StartupArena.dense; omega
  have through : a.broadcastBase+a.header ≤ a.next := by unfold StartupArena.next StartupArena.hbase StartupArena.ibase; omega
  have controls : control+8<2^w :=
    (by omega : control+8 < (ar).header.header).trans
      ((LocalRow.header_le_publicBase ar).trans_lt (by have order := (ar).writer_order; omega))
  obtain ⟨header,pointer,dirHead,_⟩ := signed_publication_fields task dir a u slot packet other old
    origin raw team subtotal fresh profile.length gates outputs width off ell (ar).cellStride guess installed controls
    (by omega : 1<2^w) bounds.fields replay.stopFit room operands boot resident
  have small : Directory.ISA.placementBound dir (tabs).privatePairs (tabs).livePairs (ar).cellStride < 2^w := by
    let v := Directory.ISA.placementBound dir (tabs).privatePairs (tabs).livePairs (ar).cellStride
    change 32*(v+1)^4 < 2^w at room
    nlinarith only [room,Nat.zero_le (v^4),Nat.zero_le (v^3),Nat.zero_le (v^2)]
  have nc : dir.candidates < 2^w := by dsimp only [Directory.ISA.placementBound] at small; omega
  have tFit : dir.teams ≤ 2^w := dimension.1 ▸ (operands (B).layout.teams (by simp [PacketOperands.values])).le
  have pFit : dir.processors ≤ 2^w := dimension.2.1 ▸ (operands (B).layout.processors (by simp [PacketOperands.values])).le
  have lit : dir.literal < 2^w := dimension.2.2.1 ▸ operands (B).layout.literal (by simp [PacketOperands.values])
  have nd : a.next < 2^w := by
    have o : origin ≤ control := by dsimp only [controlsBase,bases]; omega
    omega
  obtain ⟨_,demand⟩ := decoded_demand_header dir B (task.routeBank a.frame other) a.next origin (ar).cables (ar).cells
    start dimension operands nd fields (resident_frames a u slot packet guess base boot resident).1 (base ▸ dirHead)
  have border : origin+(ar).cables*3 ≤ (ar).publicBase := by
    have bound : origin+(ar).cables*3 ≤ control := by dsimp only [controlsBase,bases]; omega
    exact bound.trans ((Nat.le_add_right _ _).trans (controlLo.trans (LocalRow.header_le_publicBase ar)))
  rw [installed] at before after
  apply writer.signed_pinned_input task old dir fresh gates outputs width off ell raw team subtotal profile claims pad word R X
    origin a.next gap start mid N cell aux siteID edgeID portID F original live net ids wireFit hk hb positive liveWidth
    bounds fields tail before
  · simpa only [base] using after
  · exact img
  · simpa only [base] using header
  · exact demand
  · simpa only [base] using pointer
  · exact gapControl
  · rw [base]; omega
  · rw [base,dst]; exact low
  · rw [dst,len]; exact through
  · exact span
  · exact border
  · simpa only [base] using placed
  · simpa only [base] using fit
  · exact ⟨tFit,pFit,(by have h := bounds.fields; omega),lit,(by have h:=replay.stopFit; have h' := (ar).writer_order; dsimp only [CubeArena.Layout.stop] at h; omega),
      (by dsimp only [Directory.ISA.placementBound] at small; omega)⟩
  · exact (dir.directory_length_le ..).trans_lt nc
  · exact sh
  · omega
  · exact two
  · simpa only [base] using replay
  · exact count
  · exact teams
  · exact budget
  · exact million
  · exact scaled
  · exact proc
  · exact bounds.block
  · exact bounds.fields
  · exact rawSpace
  · apply (route.tables ..).1
  · exact envelope

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedPublishedWriter.lean
section

/-! # The public pin, actual raw declaration guards and the paid signed writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.LabelIndex
open RoutingISA RoutingISA.Evaluator RoutingISA.LocalRow CubeHeaderInstall TeamContraction JointHeader ProcessorSlots VPVNP.BurstRAM
open Cube.MeanChoice Cube.Tally Directory.PrivateBank
open scoped Classical

set_option maxRecDepth 5500
set_option maxHeartbeats 2400000

/-- The measured label-directory memory realizes the specified common network rows and destinations. -/
def PublishedRowPlacement {w n c : ℕ} {P A : Type*} {bits : P → ℕ} (N : Network n P bits)
    (cell : N.Site → Fin c) (recv : A → Fin c) (size : A → ℕ) (frame : ℕ) (m : Memory w) : Prop :=
  let L := LabelIndex.layout frame (readings m)
  ∃ (cnt : L.cells=c) (ends : Endpoints L (readings m)) (cables : N.CrossingEdge cell ↪ Fin L.cableCount)
    (orders : A ≃ Fin L.deliveryCount), RowPlacement (networkRows N cell recv size) (fromTables L (readings m) ends)
       (finCongr cnt.symm) (cables.sumMap orders.toEmbedding)

/-- Only the rows stored in the compact native directory determine the
receiver and its size. This also covers live slots with a zero count. -/
private theorem align_directory_receivers {n c : ℕ} {P : Type*} {bits : P → ℕ} (N : Network n P bits)
    (cell : N.Site → Fin c) (native logical : List Directory.Row) (lab : LabelIndex.Layout)
    {mem : ℕ → ℕ} (ep : LabelIndex.Endpoints lab mem) (cells : lab.cells=c)
    (edges : N.CrossingEdge cell ↪ Fin lab.cableCount) (out : Fin native.length ≃ Fin lab.deliveryCount)
    (r : Fin native.length → Fin c) (s : Fin logical.length → Fin c)
    (rs : ∀ i,(r i).val=native[i.val].cell) (ss : ∀ i,(s i).val=logical[i.val].cell) (eqn : native=logical)
    (placed : RowPlacement (networkRows N cell r (fun i => native[i.val].width)) (fromTables lab mem ep)
      (finCongr cells.symm) (edges.sumMap out.toEmbedding)) :
    ∃ f : Fin logical.length ≃ Fin lab.deliveryCount, RowPlacement (networkRows N cell s (fun i => logical[i.val].width))
      (fromTables lab mem ep) (finCongr cells.symm) (edges.sumMap f.toEmbedding) := by
  subst logical
  have same : r=s := funext (fun i => Fin.ext ((rs i).trans (ss i).symm))
  exact ⟨out,same ▸ placed⟩

variable {w dim s p depth k b d : ℕ} (task : SignedTaskArena.Layout) (dir : Directory.Layout)
  (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (other : Arg → Word w)
  (old : Fin 81 → Word w) (raw team subtotal fresh gates outputs width off ell origin gap : ℕ)
  (profile : List Bool) (claims : List (List Bool)) (pad : ℕ)
  (word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
  (R X : ℕ) (start : Memory w)
  {P : Type} [Fintype P] {bits : P → ℕ} (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells)
  (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
  {σ : Type*} [Fintype σ] (F : Fields s task.cube.cables p task.cube.cells depth k b σ) {x : σ → Bool}
  (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
  {ad : AdviceLayout} {f : BroadcastFrame}

local_atom "ar" => SignedTaskArena.Layout.cube task
local_atom "B" => a.operands u slot packet
local_atom "pub" => (B).bank (core (withDemandBase (task.routeBank a.frame other) a.next)
  origin (ar).cables (ar).cells)
local_atom "control" => controlsBase origin (ar).cables (ar).cells dir.entries (dir.teams*dir.sites)
local_atom "loc" => privateLayout a.frame origin (ar).cables (ar).cells dir.entries dir.description gap
local_atom "tabs" => bases origin (ar).cables (ar).cells dir.entries
local_atom "prev" => routingExtension (task.extension raw team subtotal old) dir origin (ar).cables (ar).cells
local_atom "ext" => signedProfileExtension task old dir origin (ar).cables (ar).cells raw team subtotal
  fresh profile.length gates outputs width off ell
local_atom "copy" => padded (spelling (profile++DeclarationBits.spelling word) claims) pad

local_atom "supply" => Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells)
local_atom "sWidth" => Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)
local_atom "sId" => reserveID (C := task.cube.cells) (suppliedID N cell edgeID portID)
local_atom "host" => Sum.elim supply (cell ∘ original)
local_atom "key" => numbered sId
local_atom "sizes" => Sum.elim sWidth (fun _ : Fin dir.entries => dir.description)

variable (rep liveRep : ℕ → ℕ × ℕ)
    (ref : Directory.BankPlacement dir rep liveRep _ (Sum.elim (Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells)) (cell ∘ original))
      (numbered (reserveID (C:=task.cube.cells) (suppliedID N cell edgeID portID)))
      (Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)) (fun _ => dir.description)))
local_atom "rr" => dir.directory rep liveRep
variable (recv : Fin (dir.directory rep liveRep).length → Fin task.cube.cells)
local_atom "dataBits" => fun i : Fin (rr).length => (rr)[i.val].width
local_atom "axis" => Fin.ofNat ((ar).n+1) (readCode ((ar).n+1) word.1)
local_atom "decl" => Prod.mk axis (fun (p : Sym2 (Fin (ar).header.d)) (j : Fin ((ar).n+1)) =>
  readCode ((ar).header.cap+1) (word.2 p j))


/-- From the authenticated pin and directory return, run the selected raw declaration on the actual post-publication RAM. -/
theorem signed_published_row_input
    (net : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k≤b) (hb : b≤w) (positive : 0<(ar).cells)
    (liveWidth : ∀ q, bits (live q)=dir.block) (bounds : dir.DestinationBounds) (fields : 0<dir.fields)
    (tail : dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2))
    {g : ℕ} (v : Fin g → Bool) (mac : TeamOpcode.Macros w 8) (postPin : Bank w) (pinMem : Memory w) (preRegs : Bank w)
    (used profCost : ℕ) {field : Pins.ProcessorFields (B).layout}
    {initial : Memory w} {bank : Bank w} (kept : BootResidence (F:=field) a u slot packet f ad pub mac copy initial bank v start)
    (pubRun : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f copy field pub mac
      v postPin pinMem preRegs start used profCost)
    (installed : packet.extension=ext) (dst : f.dst=a.broadcastBase) (len : (copy).length=a.header) (operands : (B).Fits w)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings start))
    (gapControl : ∀ i : Fin 28, readings start (control+i.val)=task.controls i.val)
    (span : a.next+7*dir.candidates≤origin) (controlLo : control+28≤(ar).header.header)
    (dimension : dir.teams=(B).layout.teams ∧ dir.processors=(B).layout.processors ∧
      dir.literal=(B).layout.literal ∧ dir.link=(B).layout.link)
    (room : Directory.ISA.wordBound (Directory.ISA.placementBound dir (tabs).privatePairs (tabs).livePairs (ar).cellStride)<2^w)
    (sh : (ar).header=geometryInputs fresh profile.length gates outputs width w (ar).header.d (ar).n (ar).header.blocks (ar).b (ar).h (ar).s)
    (two : 2≤(ar).header.d) (replay : (ar).ReplayRoom w a.frame)
    (count : f.teams=R+1) (teams : (ar).teams=R+1) (budget : (prev 0).val=X)
    (million : 1000000<2^w) (scaled : 1000000*X*(R+1)<2^w)
    (proc : 0<dir.processors)
    (rawSpace : 1000000*((ar).stop+3*dir.teams*(dir.processors*dir.literal))+2*(ar).stop<2^w)
    {α ξ : ℝ} {n link : ℕ} (route : Diagonal.RouteTableInputs ar dir α ξ n w a.frame link)
    (envelope : LabelIndex.wordEnvelope (ar).alphabet (Diagonal.ExternalSew.intercellWidth N cell+
      dir.teams*((dir.fields+1)*(dir.processors*dir.literal))) < 2^w)
    (keys : ∀ j,ref.key j=j.elim Sum.inr (fun k => Sum.inl (Sum.inl (suppliedPort N cell (live k)))))
    (rcv : ∀ i,(recv i).val=(rr)[i.val].cell) :
    let label := meanPackedLabel N cell recv dataBits (List.finRange (ar).cells) (ar).n (ar).header.d (Nat.zero_lt_of_lt two)
    let mass := declarationWeight (ar).header.blocks (ar).b (ar).K (ar).h decl label recv dataBits
    let group := fun j : Fin (ar).header.d => TeamNative.owner R mass j.val
    let owner := fun c : ℕ => if h:c<(ar).cells then group (label ⟨c,h⟩ axis) else 0
    ∃ (epoch : Returns epochPlacement pub mac postPin pinMem)
      (published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2) (mid : Memory w),
      epoch.val.2.2=mid ∧ published.val.2.2=Directory.ISA.publish mid (pub 0).val a.next rr ∧
      epoch.val.1.flatMap TeamRAM.Event.choices=[] ∧
      used+traceCost epoch.val.1+traceCost published.val.1 ≤ profCost+deliveryScanTicks dir.entries dir.teams dir.sites ∧
      ProfileRouteInputs field f pub (Pins.extendGuess v) published.val.2.2 ∧
      field.header.length=(pub 0).val ∧ (∀ count,TablePointers ((ar).table a.frame count) (readings published.val.2.2)) ∧
      Nonempty (SlottedWriter ar dir rep liveRep (B).layout pub mid a.next host key sizes) ∧
      SignedPrep.PinnedRawInput («ar»:=ar) (D:=dir) (pp:=rep) (lp:=liveRep) («pub»:=pub) (slotted:=mid) (base:=a.next)
        f prev fresh gates outputs width off ell control profile claims pad word R X ∧
      PublishedRowPlacement N cell recv dataBits (pub 0).val published.val.2.2 ∧
      (∃ scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) pub mac preRegs start,
        scan.val.2=published.val.2 ∧ traceCost scan.val.1≤deliveryScanTicks dir.entries dir.teams dir.sites) ∧
      (declarationInRange word → broadcastAllowed R X (ar).header.blocks (ar).b (ar).K (ar).h label recv dataBits word →
      Nonempty (SignedPrep.HeaderWriterReceipt ar dir rep liveRep owner decl group (B).layout f pub mac
        published.val.2.1 published.val.2.2)) ∧
      let lab := LabelIndex.layout a.frame (readings published.val.2.2)
      lab.cells=(ar).cells ∧ lab.cableCount=(ar).cables ∧ lab.deliveryCount=(rr).length ∧ lab.labels=(ar).alphabet := by
  intro label mass group owner
  obtain ⟨epoch,published,mid,lastMem,epochAt,pubAt,empty,_,cost,memEq,fit,placed,sources,pins,header,pointers,
    ⟨writer,keyEq⟩,⟨number,ep,edges,del,rcv',values,traffic⟩,scan⟩ := pubRun
  obtain ⟨_,_,_,_,state,resident⟩ := kept
  have base : (pub 0).val=a.frame := (B).frameBase_word _ operands
  have rawInput := signed_raw_writer_input task dir a u slot packet other old raw team subtotal fresh gates
    outputs width off ell origin gap profile claims pad word R X start mid N cell aux siteID edgeID portID F original live
    (Pins.extendGuess v) net ids wireFit hk hb positive liveWidth bounds fields tail writer state resident installed dst len
    (memEq ▸ pins) operands img gapControl placed fit span controlLo dimension room sh two replay count teams budget million scaled proc
    rawSpace route envelope
  have same j := (keyEq j).trans (keys j).symm
  let originalData := dir.directory (Directory.ISA.placement (readings mid) (loc).raw)
    (Directory.ISA.placement (readings mid) (tabs).livePairs)
  have dataEq : originalData=rr := writer.placement.directory_eq ref same bounds
  have newMem : published.val.2.2 = Directory.ISA.publish mid (pub 0).val a.next rr := by
    rw [base,←dataEq]; exact pubAt.trans memEq
  let fixedWriter := writer.commonPlacement ref same
  have fixedInput := rawInput.commonPlacement dataEq
  obtain ⟨order,assigned⟩ := align_directory_receivers N cell _ _ _ ep number edges del rcv' recv values rcv dataEq traffic
  have canonical : PublishedRowPlacement N cell recv dataBits a.frame lastMem := ⟨number,ep,edges,order,assigned⟩
  have actual : PublishedRowPlacement N cell recv dataBits (pub 0).val published.val.2.2 := by
    rw [base,pubAt]; exact canonical
  have order := (ar).writer_order
  have first : origin ≤ control := by dsimp only [controlsBase,bases]; omega
  have headerBelow := (LocalRow.header_le_publicBase ar).trans (by omega : (ar).publicBase ≤ (ar).stop)
  have smallControl : control+8<2^w := (by omega : control+8<(ar).header.header).trans_le headerBelow |>.trans replay.stopFit
  obtain ⟨shape,_,_,_⟩ := signed_publication_fields task dir a u slot packet other old origin raw team subtotal fresh
    profile.length gates outputs width off ell (ar).cellStride (Pins.extendGuess v) installed smallControl (by omega : 1<2^w)
    bounds.fields replay.stopFit room operands state resident
  have low : a.frame+112 ≤ a.next := by unfold StartupArena.next StartupArena.hbase StartupArena.ibase StartupArena.broadcastBase StartupArena.dense; omega
  have pinWords : BootPins pub f ext copy (Directory.ISA.publish mid a.frame a.next rr) := by
    rw [←installed,←dataEq,←memEq]; exact pins
  have basedHeader : Header a.frame origin (ar).cables (ar).cells dir.entries (readings start) := by simpa only [base] using shape
  have dims := signed_published_label_layout task dir a.frame origin a.next gap start mid rep liveRep old raw team subtotal
    fresh profile.length gates outputs width off ell pub f copy base low span (by omega) (Nat.zero_lt_of_lt two)
    rawInput.blocks replay.stopFit basedHeader placed pinWords
  refine ⟨epoch,published,mid,epochAt,newMem,empty,cost,pubAt.symm ▸ sources,header,pubAt.symm ▸ pointers,
    ⟨fixedWriter⟩,fixedInput,actual,scan,?_,?_⟩
  swap
  · rw [newMem,base]
    exact dims
  intro valid allowed
  rw [newMem] at actual
  obtain ⟨_,_,_,_,rows⟩ := actual
  let result := SignedPrep.geometricHeaderReceipt (mac:=mac) (reg:=published.val.2.1) fixedWriter f prev fresh gates outputs
    width off ell control profile claims pad word fixedInput N cell recv dataBits rows valid allowed ref (fun _ => rfl)
    published.val.2.2 newMem
  exact ⟨result⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenRawWriter.lean
section

/-! # Running one raw pin of the deployed signed reader -/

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
/-- On one exterior and at one team, authentic publication of arbitrary pin
digits yields the measured directory return. Every checked and allowed raw
declaration then supplies a writer on its exact final registers and memory. -/
theorem ChosenReader.deployedFrozenSites_raw_writer :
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
    (u : Fin (R+1)) (node : BootedPinStart SparseExterior.driver machine pub registers args col extWire u)
    (sub : Fin node.start.guessWidth → Bool),
    let dataGap := task.p.privateGap
    let rr := NativeDemands.rows N cell edgeID portID dir original live dataGap
    let rcv := NativeDemands.receiver N cell edgeID portID dir original live dataGap bounds
    let sz := fun i : Fin (rr).length => (rr)[i.val].width
    let rowPriv := NativeDemands.privatePair N cell edgeID portID dir original live dataGap
    let rowLive := NativeDemands.livePair N cell edgeID portID dir original live dataGap
    let f₀ := (machine).transferFrame u ((args) u).header ((args) u).dst
    let subRun := node.pins sub
    let used := node.used+traceCost (subRun).val.1
    let mac := install SparseExterior.driver (k+1) node.start.routines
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
    (paths : (Fin node.start.guessWidth → Bool) ≃ Full)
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
    paths sub=ret ∧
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
      (declarationInRange word → broadcastAllowed R exteriorBudget (ar).header.blocks (ar).b (ar).K (ar).h label rcv sz word →
        Nonempty (SignedPrep.HeaderWriterReceipt ar dir rowPriv rowLive owner decl group (op₀ u).layout f₀ ((pub) u) mac
          scan.val.2.1 scan.val.2.2)) ∧
      L.cells=(ar).cells ∧ L.cableCount=(ar).cables ∧ L.deliveryCount=(rr).length ∧ L.labels=(ar).alphabet := by
  intro tiles capacity desc A₀ dir gap fresh origin query guesses ordinary routed places pinned off ell sitePlace deployed slot₀ packet₀ op₀ args machine pub registers ar raw ctl tabs
    profile claims pad word dim nSites nPorts wordDepth portWidth bitWidth Port σ _ _ bits
    N cell amount siteID edgeID portID F z original live liveWidth bounds col extWire u node sub
    dataGap rr rcv sz rowPriv rowLive f₀ subRun used mac init Full header axis decl supply sWidth sId host key sizes previous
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
  have eqret : paths sub=ret := by
    obtain ⟨v,hv⟩ := paths.surjective ret
    have traceEq := spells v
    rw [hv] at traceEq
    exact (List.ofFn_injective (traceEq.symm.trans digits)) ▸ hv
  let fixedPub := (op₀ u).bank (core (withDemandBase (task.routeBank (A₀).frame (ordinary.publicWords u)) (A₀).next)
    origin ar.cables ar.cells)
  have publicWords : pub u=fixedPub := pubEq
  have normalizedKept : BootResidence (F:=pf) A₀ u slot₀ (packet₀ u) f₀ ad fixedPub mac header init
      (registers u) sub ret.val.2.2 := by rw [←publicWords]; exact kept
  have normalizedRun : PublishedPin task dir N cell edgeID portID original live A₀ u slot₀ (packet₀ u) origin dataGap f₀
      header pf fixedPub mac sub subRun.val.2.1 subRun.val.2.2 ret.val.2.1 ret.val.2.2 used (traceCost ret.val.1) := by
    rw [←publicWords]; exact published
  let ref := NativeDemands.referenceBank N cell edgeID portID dir original live dataGap liveWidth
  have keys := NativeDemands.referenceBank_key N cell edgeID portID dir original live dataGap liveWidth
  have recvWords := NativeDemands.receiver_val N cell edgeID portID dir original live dataGap bounds
  have input := signed_published_row_input task dir A₀ u slot₀ (packet₀ u) (ordinary.publicWords u)
    (signedBudgetWords rw exteriorBudget) raw u.val rw fresh (Table.size t) o field off ell origin dataGap
    profile claims pad word R exteriorBudget ret.val.2.2 N cell amount siteID edgeID portID F original live
    rowPriv rowLive ref _ net ids wireFit hk hb positive liveWidth bounds (by decide : 0<2) privateTail sub mac
    subRun.val.2.1 subRun.val.2.2 ret.val.2.1 used (traceCost ret.val.1) normalizedKept normalizedRun
    (by simpa only [shape] using installed) dst length fitted img (fun j => controls (j.castLE (by decide))) span ends
    ⟨teams,procs,lit,links⟩ words (by simpa only [shape] using guard.template) guard.two (guard.replay _ table.frameBefore)
    rfl teamCount budget guard.million guard.scaled processors guard.rawSpace table (guard.labels _ sparse) keys recvWords
  rw [←pubEq] at input
  obtain ⟨epoch,publication,mid,atEpoch,pubAt,empty,paid,sources,stored,pointers,writer,rawInput,placed,
    ⟨scan,endState,time⟩,receipt,dims⟩ := input
  have memory := congrArg Prod.snd endState
  rw [←memory] at placed dims
  subst ret
  refine ⟨rfl,epoch,publication,mid,scan,atEpoch,pubAt,empty,paid,endState,time,sources,stored,pointers,writer,
    rawInput,placed,?_,dims⟩
  intro valid allowed
  rw [endState]
  exact receipt valid allowed

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReturnedWriterScan.lean
section

/-! # The actual geometry return and its signed directory scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries
open VPVNP BurstRAM VerifierNetwork RoutingISA RoutingISA.Pins RoutingISA.Transmission
open TeamContraction TeamContraction.ProcessorSlots GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit
open Packing.RoutingOutputs CubeHeaderInstall
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Tally Cube.LabelIndex Cube.MeanChoice CellAddresses
open Directory.PrivateBank CellAddressPhysical CellAddressCircuit RoutingISA.Evaluator LocalRow TeamContraction.JointHeader CompactMachine

/-- The selected geometry return, its placement epoch and its route-guarded
directory scan, with the original emitted rows and both native time bounds. -/
def ReturnedWriterScan {w R dim : ℕ} {Port I : Type*} [Fintype I] {bits : Port → ℕ}
    (ar : CubeArena.Layout) (dir : Directory.Layout) (rows : List Directory.Row)
    (pp lp : ℕ → ℕ × ℕ) {pins : Pins.Layout} (fields : Pins.ProcessorFields pins) (f : BroadcastFrame)
    (guess : ℕ → Bool) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    {code : Code} {regs : Bank w} {ram : Memory w} (saved ret : Returns code pub mac regs ram)
    (pinRegs : Bank w) (pinMem : Memory w) (used frame base : ℕ)
    (host : I → Fin ar.cells) (key : I ↪ ℕ) (widths : I → ℕ)
    (old : Fin 81 → Word w) (fresh gates outputs field off ell ctl : ℕ)
    (profile : List Bool) (claims : List (List Bool)) (pad : ℕ) (word : Broadcast ar.n ar.header.d ar.header.cap)
    (exterior : ℕ) (N : Network dim Port bits) (cell : N.Site → Fin ar.cells)
    (recv : Fin rows.length → Fin ar.cells) (size : Fin rows.length → ℕ)
    (label : Fin ar.cells → Label (ar.n+1) ar.header.d) (decl : LengthDeclaration ar.n ar.header.d)
    (group : Fin ar.header.d → Fin (R+1)) (owner : ℕ → Fin (R+1)) : Prop :=
  saved=ret ∧
  ∃ (epoch : Returns epochPlacement pub mac pinRegs pinMem)
    (published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2) (mid : Memory w)
    (scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) pub mac saved.val.2.1 saved.val.2.2),
    let L := LabelIndex.layout frame (readings scan.val.2.2)
    epoch.val.2.2=mid ∧ published.val.2.2=Directory.ISA.publish mid (pub 0).val base rows ∧
    epoch.val.1.flatMap TeamRAM.Event.choices=[] ∧
    used+traceCost epoch.val.1+traceCost published.val.1≤traceCost ret.val.1+deliveryScanTicks dir.entries dir.teams dir.sites ∧
    scan.val.2=published.val.2 ∧ traceCost scan.val.1≤deliveryScanTicks dir.entries dir.teams dir.sites ∧
    ProfileRouteInputs fields f pub guess published.val.2.2 ∧
    fields.header.length=(pub 0).val ∧ (∀ count,TablePointers (ar.table frame count) (readings published.val.2.2)) ∧
    Nonempty (SlottedWriter ar dir pp lp pins pub mid base host key widths) ∧
    SignedPrep.PinnedRawInput (ar:=ar) (D:=dir) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=mid) (base:=base)
      f old fresh gates outputs field off ell ctl profile claims pad word R exterior ∧
    PublishedRowPlacement N cell recv size (pub 0).val scan.val.2.2 ∧
    (declarationInRange word → broadcastAllowed R exterior ar.header.blocks ar.b ar.K ar.h label recv size word →
      Nonempty (SignedPrep.HeaderWriterReceipt ar dir pp lp owner decl group pins f pub mac scan.val.2.1 scan.val.2.2)) ∧
    L.cells=ar.cells ∧ L.cableCount=ar.cables ∧ L.deliveryCount=rows.length ∧ L.labels=ar.alphabet

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenReturnedWriter.lean
section

/-! # The returned directory writer on an equal sewn-network layout -/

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
/-- The actual installed boot keeps its original site, pin and register type
when the geometry proof obtains its cell and edge counts from the sewn
network. Equality of the two layouts identifies the writer receipts. -/
theorem ChosenReader.deployedFrozenSites_returned_writer (geometry : SignedTaskArena.Layout) (same : geometry=task) :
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
    let ar := geometry.cube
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
    (u : Fin (R+1)) (node : BootedPinStart SparseExterior.driver machine pub registers args col extWire u)
    (sub : Fin node.start.guessWidth → Bool),
    let dataGap := geometry.p.privateGap
    let rr := NativeDemands.rows N cell edgeID portID dir original live dataGap
    let rcv := NativeDemands.receiver N cell edgeID portID dir original live dataGap bounds
    let sz := fun i : Fin (rr).length => (rr)[i.val].width
    let rowPriv := NativeDemands.privatePair N cell edgeID portID dir original live dataGap
    let rowLive := NativeDemands.livePair N cell edgeID portID dir original live dataGap
    let f₀ := (machine).transferFrame u ((args) u).header ((args) u).dst
    let subRun := node.pins sub
    let used := node.used+traceCost (subRun).val.1
    let mac := install SparseExterior.driver (k+1) (TeamSiteEvents.macros (w:=rw) (siteLibrary SparseExterior.driver) (nativeClock (k+1)))
    let init := processorMemory
      ((machine).processorFields u col extWire ((args) u).ibase ((args) u).hbase ((args) u).starbase) rw
    let Full := Returns (withStartup pinGeometry) ((pub) u) mac ((registers) u) init
    let header := padded (spelling (profile++DeclarationBits.spelling word) claims) pad
    let axis := Fin.ofNat ((ar).n+1) (readCode ((ar).n+1) word.1)
    let decl := Prod.mk axis (fun (p : Sym2 (Fin (ar).header.d)) (j : Fin ((ar).n+1)) =>
      readCode ((ar).header.cap+1) (word.2 p j))
    let supply := Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin geometry.cube.cells → Fin geometry.cube.cells)
    let sWidth := Sum.elim (supplyWidth N cell) (fun _ : Fin geometry.cube.cells => dataGap)
    let sId := reserveID (C := geometry.cube.cells) (suppliedID N cell edgeID portID)
    let host := Sum.elim supply (cell ∘ original)
    let key := numbered sId
    let sizes := Sum.elim sWidth (fun _ : Fin (dir).entries => (dir).description)
    let previous := routingExtension (geometry.extension raw u.val rw (signedBudgetWords rw exteriorBudget)) dir origin (ar).cables (ar).cells
    ∀ (_net : Represents N cell amount siteID edgeID portID F z) (_ids : ∀ c,(F.cells c).val=c.val)
    (_wireFit : ∀ c, guessedSize N cell c+siteSize N cell c amount+suppliedSize N cell c<2^bitWidth)
    (_hk : portWidth≤bitWidth) (_hb : bitWidth≤rw) (_positive : 0<(ar).cells)
    (_privateTail : (dir).entries*(dir).description≤(dir).teams*(dir).processors*((dir).literal/2))
    {pf : Pins.ProcessorFields (op₀ u).layout} {ad : AdviceLayout}
    (paths : (Fin node.start.guessWidth → Bool) ≃ Full)
    (_spells : ∀ v,(paths v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v)
    (ret : Full) (_digits : ret.val.1.flatMap TeamRAM.Event.choices=List.ofFn sub)
    (_kept : BootResidence (F:=pf) A₀ u slot₀ (packet₀ u) f₀ ad ((pub) u) mac header init ((registers) u) sub ret.val.2.2)
    (_published : PublishedPin geometry dir N cell edgeID portID original live A₀ u slot₀ (packet₀ u) origin dataGap f₀ header pf
      ((pub) u) mac sub (subRun).val.2.1 (subRun).val.2.2 ret.val.2.1 ret.val.2.2 used (traceCost ret.val.1))
    (_img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) z origin (readings ret.val.2.2))
    (_controls : ∀ j : Fin 37, readings ret.val.2.2 (ctl+j.val)=geometry.controls j.val)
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
    ReturnedWriterScan ar dir rr rowPriv rowLive pf f₀ (Pins.extendGuess sub) ((pub) u) mac
      (paths sub) ret subRun.val.2.1 subRun.val.2.2 used (A₀).frame (A₀).next host key sizes
      previous fresh (Table.size t) o field off ell ctl profile claims pad word exteriorBudget
      N cell rcv sz label decl group owner := by
  cases same
  intro tiles capacity desc A₀ dir gap fresh origin query guesses ordinary routed places pinned off ell sitePlace deployed slot₀ packet₀ op₀ args machine pub registers ar raw ctl tabs
    profile claims pad word dim nSites nPorts wordDepth portWidth bitWidth Port σ _ _ bits
    N cell amount siteID edgeID portID F z original live liveWidth bounds col extWire u node sub
  have result := reader.deployedFrozenSites_raw_writer physical P S fit W pos sites edges ports
    copies bundles headerFactor L t task exteriorBudget profile claims pad word N cell amount siteID edgeID
    portID F (z:=z) original live liveWidth bounds u node sub
  rw [←node.installed_routines_at] at result
  exact result

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalJointPrefixAdmission.lean
section

/-! # Admission of the directory reached by a joint signed prefix -/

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
    (B : ∀ u, BootedPinStart SparseExterior.driver G pub reg args pin ext u)
    (a : PinStart.JointPrefix id (fun u => (B u).start)) (u : Fin (R+1))
local_atom "lib" => install SparseExterior.driver n (B u).start.routines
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
/-- A team's own substitution and pre-call trace authenticate its reached
directory, including the decoded coordinate, minimum test and per-team capacity.
The directory's full profile return is precisely the dictionary entry at this pin. -/
theorem joint_published_admission
    (profile : (Fin (B u).start.guessWidth → Bool) ≃ Full)
    (spelling : ∀ v, (profile v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v)
    (ret : Full) (digits : ret.val.1.flatMap TeamRAM.Event.choices=List.ofFn (a u).1)
    (scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) (pub u) lib ret.val.2.1 ret.val.2.2)
    (stored : scan.val.2.2=pubMem)
    {dim : ℕ} {Names : Type*} {bits : Names → ℕ} (N : Network dim Names bits)
    (tile : N.Site → Fin ar.cells) (recv : Fin (dd).length → Fin ar.cells)
    (placed : PublishedRowPlacement N tile recv sizes (pub u 0).val scan.val.2.2) (hd : 0<ar.header.d) :
    let label := meanPackedLabel N tile recv sizes (List.finRange ar.cells) ar.n ar.header.d hd
    let decl : LengthDeclaration ar.n ar.header.d := (Fin.ofNat (ar.n+1) (readCode (ar.n+1) raw.1),
      fun pair j => readCode (ar.header.cap+1) (raw.2 pair j))
    let mass := declarationWeight ar.header.blocks ar.b ar.K ar.h decl label recv sizes
    let group := fun j : Fin ar.header.d => TeamNative.owner R mass j.val
    let owner := fun c : ℕ => if h:c<ar.cells then group (label ⟨c,h⟩ decl.1) else 0
    profile (a u).1=ret ∧ declarationInRange raw ∧
      broadcastAllowed R X ar.header.blocks ar.b ar.K ar.h label recv sizes raw ∧
      Nonempty (HeaderWriterReceipt ar dir pp lp owner decl group pins frame₀ (pub u) lib scan.val.2.1 scan.val.2.2) := by
  intro label decl mass group owner
  have same : profile (a u).1=ret := by
    obtain ⟨v,hv⟩ := profile.surjective ret
    have tape := spelling v
    rw [hv] at tape
    exact (List.ofFn_injective (tape.symm.trans digits)) ▸ hv
  have directory : Runs (pub u) lib (.seq PrivatePlacement.program Directory.ISA.program)
      (profile (a u).1).val.2.1 (profile (a u).1).val.2.2 scan.val.1 scan.val.2.1 pubMem := by
    rw [same,←stored]
    exact scan.property
  have boot := (B u).boot
  rw [siteLibrary_installed SparseExterior.driver n] at boot
  rw [stored] at placed
  obtain ⟨_,_,_,_,placement⟩ := placed
  have permitted := prepared_allowed frame₀ boot (B u).stable (B u).positive (B u).pins (fun v => ((B u).outputs v).1)
    profile spelling writer old fresh gates outputs bitWidth off ell controls word claims pad raw R X input
    id (a u).1 (a u).2 directory N tile recv sizes placement hd
  refine ⟨same,permitted.1,permitted.2,?_⟩
  exact ⟨SignedPrep.geometricHeaderReceipt (mac:=lib) (reg:=scan.val.2.1) writer frame₀ old fresh gates outputs
    bitWidth off ell controls word claims pad raw input N tile recv sizes placement permitted.1 permitted.2
    writer.placement (fun _ => rfl) scan.val.2.2 stored⟩

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalJointPublishedPinWriter.lean
section

/-! # The admitted writer and scan on the published pin of a joint return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.LabelIndex Cube.MeanChoice Cube.Tally Directory.PrivateBank
open RoutingISA RoutingISA.Evaluator RoutingISA.LocalRow CubeHeaderInstall TeamContraction JointHeader ProcessorSlots VPVNP.BurstRAM
open RoutingISA.CompactMachine
open scoped Classical

set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

variable {w dim s p depth k b d : ℕ} (task : SignedTaskArena.Layout) (dir : Directory.Layout)
  (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (other : Arg → Word w)
  (old : Fin 81 → Word w) (raw team subtotal fresh gates outputs width off ell origin gap : ℕ)
  (profile : List Bool) (claims : List (List Bool)) (pad : ℕ)
  (word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
  {R : ℕ} (X : ℕ)
  {P : Type} [Fintype P] {bits : P → ℕ} (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells)
  (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
  {σ : Type*} [Fintype σ] (F : Fields s task.cube.cables p task.cube.cells depth k b σ) {x : σ → Bool}
  (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
  (liveWidth : ∀ q, bits (live q)=dir.block) (bounds : dir.DestinationBounds) {ad : AdviceLayout}

local_atom "ar" => SignedTaskArena.Layout.cube task
local_atom "B" => a.operands u slot packet
local_atom "installedPub" => (B).bank (core (withDemandBase (task.routeBank a.frame other) a.next)
  origin (ar).cables (ar).cells)
local_atom "control" => controlsBase origin (ar).cables (ar).cells dir.entries (dir.teams*dir.sites)
local_atom "tabs" => bases origin (ar).cables (ar).cells dir.entries
local_atom "prev" => routingExtension (task.extension raw team subtotal old) dir origin (ar).cables (ar).cells
local_atom "ext" => signedProfileExtension task old dir origin (ar).cables (ar).cells raw team subtotal
  fresh profile.length gates outputs width off ell
local_atom "copy" => padded (spelling (profile++DeclarationBits.spelling word) claims) pad

local_atom "supply" => Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells)
local_atom "sWidth" => Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)
local_atom "sId" => reserveID (C := task.cube.cells) (suppliedID N cell edgeID portID)
local_atom "host" => Sum.elim supply (cell ∘ original)
local_atom "key" => numbered sId
local_atom "sizes" => Sum.elim sWidth (fun _ : Fin dir.entries => dir.description)

local_atom "rep" => NativeDemands.privatePair N cell edgeID portID dir original live gap
local_atom "liveRep" => NativeDemands.livePair N cell edgeID portID dir original live gap
local_atom "rr" => NativeDemands.rows N cell edgeID portID dir original live gap
local_atom "recv" => NativeDemands.receiver N cell edgeID portID dir original live gap bounds
local_atom "dataBits" => fun i : Fin (rr).length => (rr)[i.val].width
local_atom "axis" => Fin.ofNat ((ar).n+1) (readCode ((ar).n+1) word.1)
local_atom "decl" => Prod.mk axis (fun (p : Sym2 (Fin (ar).header.d)) (j : Fin ((ar).n+1)) =>
  readCode ((ar).header.cap+1) (word.2 p j))

variable {r t link inner n : ℕ} {Edge : Type} {machine : Wiring R r t d link inner n Edge}
    {pubs : Fin (R+1) → Arg → Word w} {regs : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    {col : Fin d → Bool} {wire : Exterior R r link → Bool}
    (index : TableEntry task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s → ℕ)
    (crew : ∀ i, BootedPinStart SparseExterior.driver machine pubs regs args col wire i)
    (tuple : PinStart.JointPrefix index (fun i => (crew i).start)) (i : Fin (R+1))
local_atom "lib" => install SparseExterior.driver n (crew i).start.routines
local_atom "f₀" => machine.transferFrame i (args i).header (args i).dst
local_atom "initial" => processorMemory
  (machine.processorFields i col wire (args i).ibase (args i).hbase (args i).starbase) w
local_atom "Full" => Returns (withStartup pinGeometry) (pubs i) lib (regs i) initial
local_atom "sub" => (tuple i).1
local_atom "pinRun" => (crew i).pins sub
local_atom "used" => (crew i).used+traceCost (pinRun).val.1

include liveWidth in
/-- The actual booted pin and its seven-word directory scan suffice for admission.
The returned writer and its charge use the same output registers and memory as
that scan, starting at the dictionary entry of the original prefix. -/
theorem joint_published_pin_writer
    (net : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k≤b) (hb : b≤w) (positive : 0<(ar).cells)
    (fields : 0<dir.fields)
    (tail : dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2))
    {pf : Pins.ProcessorFields (B).layout}
    (pubEq : pubs i=installedPub)
    (paths : (Fin (crew i).start.guessWidth → Bool) ≃ Full)
    (spells : ∀ v,(paths v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v)
    (ret : Full) (digits : ret.val.1.flatMap TeamRAM.Event.choices=List.ofFn sub)
    (kept : BootResidence (F:=pf) a u slot packet f₀ ad (pubs i) lib copy initial (regs i) sub ret.val.2.2)
    (pubRun : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f₀ copy pf (pubs i) lib
      sub (pinRun).val.2.1 (pinRun).val.2.2 ret.val.2.1 ret.val.2.2 used (traceCost ret.val.1))
    (installed : packet.extension=ext) (dst : (f₀).dst=a.broadcastBase) (len : (copy).length=a.header) (operands : (B).Fits w)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings ret.val.2.2))
    (gapControl : ∀ i : Fin 28, readings ret.val.2.2 (control+i.val)=task.controls i.val)
    (span : a.next+7*dir.candidates≤origin) (controlLo : control+28≤(ar).header.header)
    (dimension : dir.teams=(B).layout.teams ∧ dir.processors=(B).layout.processors ∧
      dir.literal=(B).layout.literal ∧ dir.link=(B).layout.link)
    (room : Directory.ISA.wordBound (Directory.ISA.placementBound dir (tabs).privatePairs (tabs).livePairs (ar).cellStride)<2^w)
    (sh : (ar).header=geometryInputs fresh profile.length gates outputs width w (ar).header.d (ar).n (ar).header.blocks (ar).b (ar).h (ar).s)
    (two : 2≤(ar).header.d) (replay : (ar).ReplayRoom w a.frame)
    (teams : (ar).teams=R+1) (budget : (prev 0).val=X)
    (million : 1000000<2^w) (scaled : 1000000*X*(R+1)<2^w)
    (proc : 0<dir.processors)
    (rawSpace : 1000000*((ar).stop+3*dir.teams*(dir.processors*dir.literal))+2*(ar).stop<2^w)
    {α ξ : ℝ} (route : Diagonal.RouteTableInputs ar dir α ξ n w a.frame link)
    (envelope : LabelIndex.wordEnvelope (ar).alphabet (Diagonal.ExternalSew.intercellWidth N cell+
      dir.teams*((dir.fields+1)*(dir.processors*dir.literal))) < 2^w) :
    let label := meanPackedLabel N cell recv dataBits (List.finRange (ar).cells) (ar).n (ar).header.d (Nat.zero_lt_of_lt two)
    let mass := declarationWeight (ar).header.blocks (ar).b (ar).K (ar).h decl label recv dataBits
    let group := fun j : Fin (ar).header.d => TeamNative.owner R mass j.val
    let owner := fun c : ℕ => if h:c<(ar).cells then group (label ⟨c,h⟩ axis) else 0
    paths sub=ret ∧ declarationInRange word ∧
      broadcastAllowed R X (ar).header.blocks (ar).b (ar).K (ar).h label recv dataBits word ∧
    ∃ (epoch : Returns epochPlacement (pubs i) lib (pinRun).val.2.1 (pinRun).val.2.2)
      (published : Returns Directory.ISA.program (pubs i) lib epoch.val.2.1 epoch.val.2.2) (mid : Memory w)
      (scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) (pubs i) lib
        (paths sub).val.2.1 (paths sub).val.2.2),
      let L := LabelIndex.layout a.frame (readings scan.val.2.2)
      epoch.val.2.2=mid ∧ published.val.2.2=Directory.ISA.publish mid (pubs i 0).val a.next rr ∧
      epoch.val.1.flatMap TeamRAM.Event.choices=[] ∧
      used+traceCost epoch.val.1+traceCost published.val.1≤traceCost ret.val.1+deliveryScanTicks dir.entries dir.teams dir.sites ∧
      scan.val.2=published.val.2 ∧ traceCost scan.val.1≤deliveryScanTicks dir.entries dir.teams dir.sites ∧
      ProfileRouteInputs pf f₀ (pubs i) (Pins.extendGuess sub) published.val.2.2 ∧
      pf.header.length=(pubs i 0).val ∧ (∀ count,TablePointers ((ar).table a.frame count) (readings published.val.2.2)) ∧
      Nonempty (SlottedWriter ar dir rep liveRep (B).layout (pubs i) mid a.next host key sizes) ∧
      SignedPrep.PinnedRawInput («ar»:=ar) (D:=dir) (pp:=rep) (lp:=liveRep) (pub:=pubs i) (slotted:=mid) (base:=a.next)
        f₀ prev fresh gates outputs width off ell control profile claims pad word R X ∧
      PublishedRowPlacement N cell recv dataBits (pubs i 0).val scan.val.2.2 ∧
      Nonempty (SignedPrep.HeaderWriterReceipt ar dir rep liveRep owner decl group (B).layout f₀ (pubs i) lib
        scan.val.2.1 scan.val.2.2) ∧
      L.cells=(ar).cells ∧ L.cableCount=(ar).cables ∧ L.deliveryCount=(rr).length ∧ L.labels=(ar).alphabet := by
  intro label mass group owner
  have normalizedKept : BootResidence (F:=pf) a u slot packet f₀ ad installedPub lib copy initial
      (regs i) sub ret.val.2.2 := by rw [←pubEq]; exact kept
  have normalizedRun : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap
      f₀ copy pf installedPub lib sub (pinRun).val.2.1 (pinRun).val.2.2 ret.val.2.1 ret.val.2.2 used
      (traceCost ret.val.1) := by rw [←pubEq]; exact pubRun
  let ref := NativeDemands.referenceBank N cell edgeID portID dir original live gap liveWidth
  have keys := NativeDemands.referenceBank_key N cell edgeID portID dir original live gap liveWidth
  have rcv := NativeDemands.receiver_val N cell edgeID portID dir original live gap bounds
  have fixed := signed_published_row_input task dir a u slot packet other old raw team subtotal fresh gates outputs
    width off ell origin gap profile claims pad word R X ret.val.2.2 N cell aux siteID edgeID portID F original live
    rep liveRep ref recv net ids wireFit hk hb positive liveWidth bounds fields tail sub lib (pinRun).val.2.1 (pinRun).val.2.2
    ret.val.2.1 used (traceCost ret.val.1) normalizedKept normalizedRun installed dst len operands img gapControl span controlLo
    dimension room sh two replay rfl teams budget million scaled proc rawSpace route envelope keys rcv
  rw [←pubEq] at fixed
  obtain ⟨epoch,published,mid,atEpoch,pubAt,empty,paid,sources,header,pointers,⟨writer⟩,input,placed,⟨scan,endState,time⟩,_,dims⟩ := fixed
  have memory := congrArg Prod.snd endState
  rw [←memory] at placed dims
  obtain ⟨eqn,valid,allowed,receipt⟩ := BootedPinStart.joint_published_admission index crew tuple i writer prev
    fresh gates outputs width off ell control profile claims pad word X input paths spells ret digits scan (memory.trans pubAt)
    N cell recv placed (Nat.zero_lt_of_lt two)
  subst ret
  exact ⟨rfl,valid,allowed,epoch,published,mid,scan,atEpoch,pubAt,empty,paid,endState,time,sources,header,pointers,
    ⟨writer⟩,input,placed,receipt,dims⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end
