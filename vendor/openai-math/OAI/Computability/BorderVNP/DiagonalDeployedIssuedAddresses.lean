-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.FragmentTaskDirectoryFields
import OAI.Computability.BorderVNP.DiagonalPositiveHeaderReturns
import OAI.Computability.BorderVNP.GeometryGateCeiling
import OAI.Computability.BorderVNP.DiagonalCalendarTaskRoom
import OAI.Computability.BorderVNP.PackedRetainedFields
import OAI.Computability.BorderVNP.DiagonalDemandFreeOwner
import OAI.Computability.BorderVNP.DiagonalCommonHeaderExtent
import OAI.Computability.BorderVNP.DiagonalHostReportRectangles
import OAI.Computability.BorderVNP.DiagonalOwnedReportReconstruction

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalFrozenSignedInstallation.lean
section

/-! # The single signed geometry and private-data installation fixed before the input pins -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule EnrichedOuter
open Shortening Shortening.Adaptive Packing.Inherited
open BorderVNP.Epoch BorderVNP.Epoch.Round
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} [NeZero D] {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally rw pinWidth pc a link ec d : ℕ}
    (reader : ChosenReader chart (R+1) r mult tally rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
local_atom "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
local_atom "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)

local_atom "axes" => Fintype.card (Epoch.Cube D)
variable {gridOrder : Fin (GridHosts.tileCount (Fintype.card (Epoch.Cube D)) d) ≃ (Fin (Fintype.card (Epoch.Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D (Fintype.card (Epoch.Cube D)) d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin (Fintype.card (Epoch.Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    {T copies headerFactor Q : ℕ} {schedule : PackedHistoryCircuit.Normalized.SiteSchedule paid}
    (plan : PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan schedule (k+1) r d T copies headerFactor Q)
    (valuation entry totals : Fin (R+1) → ℕ) (old : Fin (R+1) → Fin 81 → Word rw)
    (L : Routing.WireLayout (R+1) r link) (boot : Stripe) (bootBits : Fin (R+1) → List Bool)
    {σ : Type} [Fintype σ] (x : σ → Bool)
local_atom "G₀" => tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw)
  (e:=ec) (width:=rw+1) (k:=k) (a:=tail) physical fit indexWidth
variable (bottomTable : (seedBundle (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec)
      (width:=rw+1) (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical
      fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fintype.card (Epoch.Cube D)) d gridOrder pos copies).Tables K)
    (wr : WidthRanges schedule (d+1) T (60*logWidth r (k+1))) (hm : 0 < «m»)
    (widths : ℕ → ℕ) (slots : ∀ j, Machine.Guess schedule (d+1) (fun _ _ => 60*logWidth r (k+1)) j ≃ Fin (widths j))
    {reserve o field : ℕ} (fits : broadcastWidth (fan schedule) widths T ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ Packing.Inherited.FrozenTape.ProgramSchemas.outerPins schedule (d+1)
      (60*logWidth r (k+1)) (Boundary.seedFormat (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw)
        (e:=ec) (width:=rw+1) (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical
        fit ((pairedTableParameters (k+1) s+2)*pinWidth)) gridOrder pos copies) T) (Fin o × Fin field))
    (U deg : ℕ)
local_atom "tag" => ParseTable.signedLiteralCode (s:=s) ord
local_atom "tiles" => GridHosts.tileCount (Fintype.card (Epoch.Cube D)) d
local_atom "bundles" => (fan schedule)^T
local_atom "blockSize" => GridHosts.inputBlockWidth r (k+1) axes d
local_atom "dB" => seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))))
local_atom "arena" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local_atom "dir" => freeDirectory R r (arena).literal link tiles blockSize (bundles*tiles) dB
local_atom "ringHeader" => WorkWords.grouped (CoverScale.sites (Epoch.Cube D) (d+1)) (copies*blockSize)
local_atom "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local_atom "fmt" => Boundary.seedFormat G₀ gridOrder pos copies
local_atom "input" => plan.frozenStart G₀ gridOrder pos σ
local_atom "geo" => (plan.execute G₀ gridOrder pos σ).choose
local_atom "seed" => plan.frozenLeaf G₀ gridOrder pos W tag sites edges ports bottomTable x
local_atom "M" => plan.compiled.machine
local_atom "steps" => plan.compiled.tapeSteps fmt ringHeader key wr hm
local_atom "hist" => compile steps T le_rfl (repeatLeaf (fan schedule) input T)
local_atom "nativeOrder" => broadcastOrder (fan schedule) widths slots T
local_atom "ceiling" => geometryGateCeiling U deg r (k+1)
local_atom "table" => reservedGeometryTable hist nativeOrder fits emit x ceiling
local_atom "code" => (M).nativeCode seed geo x rfl widths slots fits
local_atom "data" => reader.frozenSignedData physical P S fit W pos sites edges ports copies bundles
  headerFactor valuation entry totals old L table boot bootBits (7*(dir).candidates)

set_option maxHeartbeats 1800000 in
/-- The concrete table and source slots are fixed together before the live index,
raw common profile, substituted pin and exterior are assigned. The original
weighted polynomial query, complete public guard, fixed gate count and emitted
packet words hold on this single installation. -/
theorem ChosenReader.frozenInstallation (gateFit : (geometryTable hist nativeOrder fits emit x).size ≤ ceiling) :
    (table).size = ceiling ∧
    (∀ raw : Fin reserve → Bool, GeometryOutput.validBit table (Sum.elim raw Fin.elim0)=true ↔
      ∃! q : (packHistory seed (M).epoch T).Index, (code q).val=raw) ∧
    (∀ q : (packHistory seed (M).epoch T).Index, nativeTableWords table (code q).val = fun i =>
      ParseBatchSort.value (fun j => emit.eval (Sum.elim (Sum.elim x (code q).val)
        (output steps T le_rfl (repeatLeaf (fan schedule) input T) x ((M).packBits seed T le_rfl q))) (i,j))) ∧
    ∀ (F Gadget : Type) [CommRing F] (values : Gadget → F) (u : Fin (R+1)) (pin : Fin indexWidth → Bool)
      (wire : Exterior R r link → Bool),
      let installed := wiringWith physical P data indexWidth link (k+1) ec fit
      (∑ z : W.Hidden pos, (W.seedGrid pos).value
        (fun v b g => interpret values (W.seedTags pos z v b g)) (fun i _ => publicBits installed u pin wire i)) =
      MvPolynomial.map (Int.castRingHom F) (∑ inside : Wires.Edge r 64 rw ec (rw+1) → Bool,
        ∏ i, labelQuery (Fin.last k) (0 : ParseTable.State (Fin (k+1) × Bool) s) (installed.word pin wire inside u i)) := by
  refine ⟨(geometryTable hist nativeOrder fits emit x).reserve_size ceiling gateFit,?_,?_,?_⟩
  · exact plan.frozenProfile_valid G₀ gridOrder pos W tag sites edges ports bottomTable x wr hm widths slots fits emit ceiling
  · exact plan.frozenProfile_words G₀ gridOrder pos W tag sites edges ports bottomTable x wr hm widths slots fits emit ceiling
  · intro F Gadget _ values u pin wire
    exact reader.frozenSignedData_query physical P S fit W pos sites edges ports copies bundles headerFactor valuation
      entry totals old L table boot bootBits (7*(dir).candidates) values u pin wire

section InstalledBoot

open RoutingISA.Evaluator JointHeader BorderVNP.Cube RoutingISA.CompactMachine

variable (task : Fin (R+1) → SignedTaskArena.Layout) (rawBase teamBase totalBase : Fin (R+1) → ℕ)
    (cubeD cubeN cubeBlocks box lanes symbols : ℕ)

local_atom "installedGap" => 7*(dir).candidates
local_atom "fresh" => StartupArena.next arena+installedGap
local_atom "off" => StartupArena.literal arena/4
local_atom "ell" => GeometryAdviceRate.stripeWidth
  (GeometryOutput.packetCount reserve (Table.size table) o field*rw) r
local_atom "st" => Allocation.stripe fresh reserve (Table.size table) o field off ell
local notation3 (prettyPrint := false) "signedOld" u => (task u).extension (rawBase u) (teamBase u) (totalBase u) (old u)
local_atom "imageOld" => fun u : Fin (R+1) => CubeHeaderInstall.pinFields (signedOld u)
  (Allocation.stop fresh reserve (Table.size table) o field rw) cubeD (cubeN+1) (lanes*box) cubeBlocks reserve
  (Physical.declarationCap cubeN cubeD cubeBlocks box lanes symbols)
local notation3 (prettyPrint := false) "overlay₀" v => CubeHeaderInstall.jointFields v fresh reserve (Table.size table) o field
  off ell cubeD cubeN cubeBlocks box lanes symbols
local_atom "signedExt" => fun u : Fin (R+1) => overlay₀ (signedOld u)
local_atom "signedPlace" => fun u : Fin (R+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (signedExt u)
local_atom "T₀" => reader.frozenSignedData physical P S fit W pos sites edges ports copies bundles
  headerFactor valuation entry totals imageOld L table boot bootBits installedGap
local_atom "geomBits" => fun _ : Fin (R+1) =>
  GeometryAdvice.serialized (GeometryAdvice.packet (w:=rw) fresh (Allocation.packed fresh reserve (Table.size table) o field rw)
    table (fun i => StartupArena.broadcastBase arena+1+Fin.val i))
local_atom "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord) sites edges ports
  copies bundles (headerFactor*logWidth r (k+1))
local_atom "adOff" => adviceOffsetWith physical r 32 64 rw (k+1)
local_atom "first" => freeStartWith physical r 32 64 rw (k+1)

set_option maxHeartbeats 2600000 in
/-- Select the physical boot for every live pin from one frozen installation.
The shortened public profile, original private W, all signed and cube fields,
and the reserved reference packet therefore agree on the same sewn wiring. -/
theorem ChosenReader.frozenInstallation_boots (fixed : Routing.Block (R+1))
    (regions : JointRoom dir first a boot st) (copyRoom : reader.packetBitCount ≤ r)
    (memFit : (arena).next < 2^rw) (hw : 0<rw) :
    let installed := T₀
    let sewn := SewnTape.wiring (regs:=64) (w:=rw) (ec:=ec) (width:=rw+1) physical fit
      (installed.enrichedFree physical P (k+1) ec link) indexWidth
    let packets := fun u : Fin (R+1) => reader.packetAt (signedPlace u)
    let args := fun u => (arena).unitAddresses adOff (packets u)
    let frame := fun u => sewn.transferFrame u (args u).header (args u).dst
    (∀ u, (args u).Fitted sewn u (packets u) (installed.publicWords u) adOff ∧
      packetUnitBudget (args u).advice.count rw (frame u)
        (sewn.pinLayout u (args u).ibase (args u).hbase (args u).starbase) ≤ installed.limit.val) →
    ∃ B : (pin : Fin indexWidth → Bool) → (x : {z // PositiveExterior sewn args pin rw z}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver sewn installed.publicWords installed.registers args pin x.val u,
    ∀ pin x u, let ad := args u
      let F := sewn.processorFields u pin x.val ad.ibase ad.hbase ad.starbase
      let pub := installed.publicWords u
      let hdr := observed L x.val fixed
      let mem := (B pin x u).memory
      (B pin x u).used ≤ installed.limit.val ∧ BootHeaderState F (frame u) ad.advice (packets u) pub hdr (B pin x u).out mem ∧
        JointImage dir first a boot st (bootBits u) (geomBits u) strings u.val F ∧
        LocalRow.BootPins pub (frame u) (signedExt u) hdr mem ∧
        ∀ j : Fin 81, mem ((pub 0).val+31+j.val) = (task u).extension (rawBase u) (teamBase u) (totalBase u)
          (overlay₀ (old u)) j := by
  intro installed sewn packets args frame ready
  let runs := reader.frozenSignedBoot physical P S fit W pos sites edges ports copies bundles headerFactor
    valuation entry totals old L table boot bootBits installedGap task rawBase teamBase totalBase cubeD cubeN cubeBlocks box
    lanes symbols fixed regions copyRoom memFit hw ready
  exact ⟨fun pin => (runs pin).choose,fun pin => (runs pin).choose_spec⟩

end InstalledBoot

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalDeployedFrozenBoots.lean
section

/-! # Physical boot on the fully deployed signed site table -/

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


open RoutingISA.Evaluator JointHeader BorderVNP.Cube RoutingISA.CompactMachine

local_atom "actual" => reader.deployedFrozenSites physical P S fit W pos sites edges ports copies bundles
  headerFactor L t task exteriorBudget
local_atom "sewn" => SewnTape.wiring (regs:=64) (w:=rw) (ec:=ec) (width:=rw+1) physical fit
  ((actual).enrichedFree physical P (k+1) ec link) indexWidth
local_atom "adOff" => adviceOffsetWith physical r 32 64 rw (k+1)
local_atom "rawBase" => SignedTaskArena.rawAddress A₀ task.cube.header.profile task.cube.n
  task.cube.header.d task.cube.header.cap
local_atom "off" => (A₀).literal/4
local_atom "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
local_atom "st" => Allocation.stripe fresh reserve (Table.size t) o field off ell
local notation3 (prettyPrint := false) "installed" u => Allocation.fields (pinned u) fresh reserve (Table.size t) o field off ell
local notation3 (prettyPrint := false) "loc" u => ReaderPlacement.inArena A₀ (places u).valuation (places u).entry (places u).totals (installed u)
local notation3 (prettyPrint := false) "pk" u => reader.packetAt (loc u)
local_atom "args" => fun u : Fin (R+1) => (A₀).unitAddresses adOff (pk u)
local_atom "geomBits" => GeometryAdvice.serialized (GeometryAdvice.packet (w:=rw) fresh
  (Allocation.packed fresh reserve (Table.size t) o field rw) t (fun i => (A₀).broadcastBase+1+Fin.val i))
local_atom "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord) sites edges ports
  copies bundles (headerFactor*logWidth r (k+1))
local notation3 (prettyPrint := false) "frame" u => (sewn).transferFrame u L.header (A₀).broadcastBase
local notation3 (prettyPrint := false) "full" u => signedProfileExtension task (signedBudgetWords rw exteriorBudget) dir origin
  task.cube.cables task.cube.cells rawBase (Fin.val u) rw fresh reserve (Table.size t) o field off ell

/-- For all live indices, choose a physical boot on the deployed signed literal
before selecting any local continuation. The reference bits, signed guard budget,
original verifier rows and entire gate stripe are those of this same deployment. -/
theorem ChosenReader.deployedFrozenSites_boots (fixed : Routing.Block (R+1))
    (regions : JointRoom dir first a (signedBootStripe first) st) (copiesFit : reader.packetBitCount≤r)
    (memFit : (A₀).next<2^rw) (hw : 0<rw) (three : 2<R+1) (hdr : 0<L.header) (cap : L.header≤r*link)
    (clock : ∀ u, packetUnitBudget ((args) u).advice.count rw (frame u)
      ((sewn).pinLayout u ((args) u).ibase ((args) u).hbase ((args) u).starbase)≤S.limit.val) :
    (∀ u, ((args) u).Fitted sewn u (pk u) ((actual).publicWords u) adOff ∧
      (pk u).reference=(boxPinCodec (pairedTableParameters (k+1) s) reader.rankFits reader.boxFits).encode reader.star) ∧
    ∃ B : (pin : Fin indexWidth → Bool) → (x : {z // PositiveExterior sewn args pin rw z}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver sewn (actual).publicWords (actual).registers args pin x.val u,
    ∀ pin x u, let ad := (args) u
      let F := (sewn).processorFields u pin x.val ad.ibase ad.hbase ad.starbase
      let pub := (actual).publicWords u
      let header := observed L x.val fixed
      let m := (B pin x u).memory
      (B pin x u).used≤(actual).limit.val ∧ BootHeaderState F (frame u) ad.advice (pk u) pub header (B pin x u).out m ∧
        JointImage dir first a (signedBootStripe first) st [] geomBits strings u.val F ∧
        LocalRow.BootPins pub (frame u) (full u) header m ∧ ∀ j : Fin 81, m ((pub 0).val+31+j.val)=(full u) j := by
  have fitted (u : Fin (R+1)) : ((args) u).Fitted sewn u (pk u) ((actual).publicWords u) adOff := by
    change ((args) u).Fitted sewn u (pk u) ((reader.siteOperandsWith physical P ordinary (fun j => loc j)
      fit L.header u).bank ((ordinary).publicWords u)) adOff
    rw [reader.siteOperands_arenaWith physical P ordinary fit (fun j => (places j).valuation)
      (fun j => (places j).entry) (fun j => (places j).totals) (fun j => installed j) L u]
    exact fitted_programArena physical P actual fit L.header reader.packetBitCount u (pk u) ((ordinary).publicWords u)
      three hdr cap (reader.packetAt_length (loc u)).le copiesFit memFit
  refine ⟨fun u => ⟨fitted u,?_⟩,?_⟩
  · rfl
  let runs := reader.frozenSignedBoot physical P ordinary fit W pos sites edges ports copies bundles headerFactor
    (fun u => (places u).valuation) (fun u => (places u).entry) (fun u => (places u).totals) (fun _ => routed)
    L t (signedBootStripe first) (fun _ => []) gap (fun _ => task) (fun _ => rawBase) Fin.val (fun _ => rw)
    task.cube.header.d task.cube.n task.cube.header.blocks task.cube.b task.cube.h task.cube.s
    fixed regions copiesFit memFit hw (fun u => ⟨fitted u,clock u⟩)
  refine ⟨fun pin => (runs pin).choose,?_⟩
  intro pin x u ad F pub header m
  obtain ⟨paid,boot,real,cube,loaded⟩ := (runs pin).choose_spec x u
  have eqn : (installed u)=full u := by
    apply reader.deployedFrozenSites_fields
  refine ⟨paid,boot,real,eqn ▸ cube,?_⟩
  intro j
  exact (loaded j).trans ((congrFun (task.extension_joint rawBase u.val rw routed fresh reserve (Table.size t)
    o field off ell task.cube.header.d task.cube.n task.cube.header.blocks task.cube.b task.cube.h task.cube.s).symm j).trans
    (congrFun eqn j))

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalDeployedIssuedAddresses.lean
section

/-! # Native reference addresses on the installed signed task -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Packing PackedHistoryCircuit VPVNP BurstRAM TeamContraction TeamContraction.ProcessorSlots
open RoutingISA RoutingISA.Pins RoutingISA.Transmission GeometryAdvice GeometryFrameEncoding
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins RoutingISA.Evaluator RoutingISA.CompactMachine
open RoutingISA.CellDispatch TeamSite
open scoped Classical

section Addresses

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E] {R r rw pinWidth : ℕ}
    (reader : ChosenReader chart (R+1) r rw rw rw pinWidth)

/-- Compute the actual reference and pin addresses once for a supplied
startup arena and signed task. The directory already carries the frozen
source counts and the gate stripe uses the actual reserved table size. -/
noncomputable def ChosenReader.deployedReferenceAddresses (area : StartupArena) (t : SignedTaskArena.Layout)
    (directory : Packing.Directory.Layout) (advice outside start profile gates outputs field : ℕ) :
    Fin (R+1) → UnitAddresses :=
  let origin := Allocation.dest start profile gates outputs field
  let route := routingExtension (signedBudgetWords rw outside) directory origin t.cube.cables t.cube.cells
  let stripe := GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount profile gates outputs field*rw) r
  fun u =>
    let placed := reader.frozenTaskPlacement t area u route
    let pinned := CubeHeaderInstall.pinFields placed.extension (Allocation.stop start profile gates outputs field rw)
      t.cube.header.d (t.cube.n+1) (t.cube.h*t.cube.b) t.cube.header.blocks profile
      (BorderVNP.Cube.Physical.declarationCap t.cube.n t.cube.header.d t.cube.header.blocks t.cube.b t.cube.h t.cube.s)
    let ext := Allocation.fields pinned start profile gates outputs field (area.literal/4) stripe
    area.unitAddresses advice (reader.packetAt (ReaderPlacement.inArena area placed.valuation placed.entry placed.totals ext))

end Addresses

end Diagonal

end BorderVNP
end Computability
end OAI

end
