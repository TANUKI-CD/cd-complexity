-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.DiagonalFrozenSignedTask
import OAI.Computability.BorderVNP.FragmentTaskDirectoryFields
import OAI.Computability.BorderVNP.RoutingISASignedPrepReportDirectory
import OAI.Computability.BorderVNP.GeometryGateCeiling
import OAI.Computability.BorderVNP.DiagonalRegisteredOwnerCoordinates
import OAI.Computability.BorderVNP.PackedBottomRetainedBudget
import OAI.Computability.BorderVNP.DiagonalDemandFreeOwner
import OAI.Computability.BorderVNP.DiagonalHostReportRectangles
import OAI.Computability.BorderVNP.DiagonalSignedDictionaryRoom

-- OAI/Computability/BorderVNP/DiagonalFrozenSignedDeployment.lean
section

/-! # One installed signed site table for all exterior assignments and pins -/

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
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
local notation "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)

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

/-- Word zero of the previous extended header carries the exterior traffic limit
that each team's integral scheduling guard actually tests. -/
def signedBudgetWords (w X : ℕ) (j : Fin 81) : Word w :=
  if j=0 then TeamTapeInputEmit.word w X else 0

local notation "tiles" => GridHosts.tileCount axes d
local notation "capacity" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "desc" => seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget capacity)
local notation3 (prettyPrint := false) "A₀" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local notation "dir" => freeDirectory R r (StartupArena.literal A₀) link tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) desc
local notation "gap" => 7*(Directory.Layout.candidates dir)
local notation "fresh" => StartupArena.next A₀+gap
local notation "origin" => Allocation.dest fresh reserve (Table.size t) o field
local notation "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth rw (paid.Entry ⊕ ι))
local notation "guesses" => Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
  (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
local notation3 (prettyPrint := false) "ordinary" => SignedTaskArena.withOrdinary S (fun _ => task) A₀
  (fun _ => origin) (fun _ => 0) (fun _ => query) (fun _ => guesses) (fun _ => reader.gates)
local notation3 (prettyPrint := false) "routed" => routingExtension (signedBudgetWords rw exteriorBudget)
  dir origin task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "places" u => reader.frozenTaskPlacement task A₀ u routed
local notation3 (prettyPrint := false) "pinned" u => CubeHeaderInstall.pinFields (places u).extension
  (Allocation.stop fresh reserve (Table.size t) o field rw) task.cube.header.d (task.cube.n+1)
  (task.cube.h*task.cube.b) task.cube.header.blocks reserve
  (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
local notation "first" => freeStartWith physical r 32 64 rw (k+1)

/-- Install the actual original verifier, reserved gate table and seven-word demand stream.
The task's own scalar, valuation and result banks determine every reader address.
One copy of this site table serves every pin and every public profile at this length. -/
noncomputable def ChosenReader.deployedFrozenSites : SiteData R r 64 32 rw a :=
  reader.frozenSignedData physical P ordinary fit W pos sites edges ports copies bundles headerFactor
    (fun u => (places u).valuation) (fun u => (places u).entry) (fun u => (places u).totals)
    (fun u => pinned u) L t (signedBootStripe first) (fun _ => []) gap

/-- A different per-history route layout with the same fixed broadcast length gives
the same deployed site table, ordinary operands, reference positions and program. -/
theorem ChosenReader.deployedFrozenSites_header (later : Routing.WireLayout (R+1) r link) (same : L.header=later.header) :
    reader.deployedFrozenSites physical P S fit W pos sites edges ports copies bundles headerFactor L t task exteriorBudget =
    reader.deployedFrozenSites physical P S fit W pos sites edges ports copies bundles headerFactor later t task exteriorBudget := by
  unfold ChosenReader.deployedFrozenSites
  cases L
  cases later
  cases same
  rfl

/-- With all three real overlays the transmitted extended frame is the signed
routing publisher's own full array, including the descriptor, count and cube fields. -/
theorem ChosenReader.deployedFrozenSites_fields (u : Fin (R+1)) :
    let off := (A₀).literal/4
    let ell := GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
    let raw := SignedTaskArena.rawAddress A₀ task.cube.header.profile task.cube.n task.cube.header.d task.cube.header.cap
    Allocation.fields (pinned u) fresh reserve (Table.size t) o field off ell =
      signedProfileExtension task (signedBudgetWords rw exteriorBudget) dir origin task.cube.cables task.cube.cells raw u.val rw
        fresh reserve (Table.size t) o field off ell := by
  intro off ell raw
  exact signed_geometry_packet task (signedBudgetWords rw exteriorBudget) dir origin task.cube.cables task.cube.cells raw u.val rw
    fresh reserve (Table.size t) o field off ell

/-- The scheduling guard reads the chosen limit through both the signed and
routing overlays. The processor can represent the entire exterior budget. -/
theorem signedBudgetWords_routed {w : ℕ} (task : SignedTaskArena.Layout) (directory : Directory.Layout)
    (raw team subtotal src cables cells X : ℕ) (fit : X<2^w) :
    (routingExtension (task.extension raw team subtotal (signedBudgetWords w X)) directory src cables cells 0).val = X := by
  change X % 2^w % 2^w = X
  rw [Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt fit]

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenBootMeter.lean
section

/-! # The signed processor's actual startup cost before selecting any site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamScales TeamSite
open FieldProcessor (Scale freeWidth)
open scoped Classical

variable {Q Γ : Type} [Fintype Q] {μ g r n R w ec pins : ℕ} {α ξ : ℝ}
    {eval : Code} {lib : Fin 8 → Macro Q Γ μ g} {mark : Fin 8 → Γ}
local notation "prog" => Code.program (withStartup eval)
local notation "physical" => TimedProcessor.machine prog lib mark
local notation "width₀" => freeWidth physical α 32 64 r w n
local notation "ell" => link ξ (R+1) n
variable {geo : Scale (TimedProcessor.machine (withStartup eval).program lib mark) ((withStartup eval).slots+1)
    64 32 α ξ r n R w ec} {header copied : ℕ} {pack : Fin (R+1) → ReferencePacket w pins}

/-- The timed initialization bound also applies after replacing the literal
advice, since neither physical frame size counts the contents of its bits. -/
theorem AllocatedPacketReady.installedTicks (ready : AllocatedPacketReady eval lib mark geo header copied pack)
    (site : SiteData R r 64 32 w width₀) (u : Fin (R+1)) :
    let ad := (programArena physical R r w n width₀ ell header copied).unitAddresses
      (adviceOffsetWith physical r 32 64 w n) (pack u)
    let wire := wiringWith physical prog site pins ell n ec geo.fits
    packetUnitBudget ad.advice.count w (wire.transferFrame u ad.header ad.dst)
      (wire.pinLayout u ad.ibase ad.hbase ad.starbase) ≤ ticks ξ r n := by
  intro ad wire
  let patched := wiringWith physical prog (site.withPacket pack) pins ell n ec geo.fits
  have cost : packetUnitBudget ad.advice.count w (patched.transferFrame u ad.header ad.dst)
      (patched.pinLayout u ad.ibase ad.hbase ad.starbase) ≤ ticks ξ r n :=
    (ready site (fun _ _ => 0) u).2
  have len : patched.program.length=wire.program.length := rfl
  simpa only [Wiring.transferFrame,Wiring.pinLayout,len] using cost

end TeamContraction.ProcessorSlots

namespace Diagonal

open Crossing Branch PackedHistoryCircuit.Normalized VPVNP BurstRAM
open TeamContraction TeamContraction.ProcessorSlots TeamSite TeamScales Filter
open RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine
open FieldProcessor (Scale freeWidth)
open scoped Classical

section Reader

variable {F K : Type} [Field F] [Field K] {D m : ℕ} {G : PaidIdentity F D m}
    {ι : Type} [Fintype ι] {aux : ι → F} {q k size : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {common : CommonField G aux q k size ord} {chart : AdvisedBranch common}
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    {R r w pin ec : ℕ} {α ξ : ℝ} (cube : FixedCube K)
    (reader : ChosenReader chart (R+1) r w w w pin)

local notation3 (prettyPrint := false) "physical" => cube.signedSiteProgram G
local notation3 (prettyPrint := false) "eval" => signedBody (cube.cubeID G)
local notation3 (prettyPrint := false) "P" => (signedProgram (cube.cubeID G)).program
local notation3 (prettyPrint := false) "ell" => link ξ (R+1) (k+1)
local notation3 (prettyPrint := false) "a" => freeWidth physical α 32 64 r w (k+1)
local notation3 (prettyPrint := false) "pins" => (pairedTableParameters (k+1) size+2)*pin

variable (geo : Scale (cube.signedSiteProgram G) ((withStartup (signedBody (cube.cubeID G))).slots+1)
    64 32 α ξ r (k+1) R w ec) (L : Routing.WireLayout (R+1) r (link ξ (R+1) (k+1)))
local notation3 (prettyPrint := false) "arena" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a ell L.header
local notation3 (prettyPrint := false) "base" => adviceOffsetWith physical r 32 64 w (k+1)

/-- The measured gather, common-header copy and native pin startup on each
site at this length. The operand placement and literal table may vary
after the absolute simulation cutoff has been chosen. -/
def ChosenReader.FrozenBootMeter : Prop :=
  ∀ (valuation entry total : Fin (R+1) → ℕ) (ext : Fin (R+1) → Fin 81 → Word w)
    (site : SiteData R r 64 32 w a) (u : Fin (R+1)),
    let packet := reader.packetAt (ReaderPlacement.inArena arena (valuation u) (entry u) (total u) (ext u))
    let ad := (arena).unitAddresses base packet
    let wire := wiringWith physical P site pins ell (k+1) ec geo.fits
    packetUnitBudget ad.advice.count w (wire.transferFrame u ad.header ad.dst)
      (wire.pinLayout u ad.ibase ad.hbase ad.starbase) ≤ ticks ξ r (k+1)

end Reader

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1600000 in
/-- The deadline is met simultaneously for the installed signed program on
the stretched sequence. The choice of scale precedes every field chart,
charged reader, site literal and operand bank. -/
theorem JointSchedule.eventually_frozen_boot_meter (φ : K →+* F) (q : ℕ)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c power : ℕ) :
    ∀ᶠ k : ℕ in atTop, let n := k+1
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n
      let w := b.physical.word n
      let ξ := (s.τ:ℝ)/5
      let ec := Wires.sortExponent (block ξ n)
      let T := f (adviceScale b.σ b.ρ n)
      ∃ geo : Scale (cube.signedSiteProgram G) ((withStartup (signedBody (cube.cubeID G))).slots+1)
        64 32 s.α ξ r n R w ec,
      ∀ {size : ℕ} {ord : Fin n × Bool ≃ Fin (2*n)}
        {common : CommonField G (φ ∘ cube.table) q k size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart (R+1) r w w w (T+6)), reader.charge ≤ c*(T+1)^power →
        ∀ L : Routing.WireLayout (R+1) r (link ξ (R+1) n), 0<L.header → reader.FrozenBootMeter cube geo L := by
  filter_upwards [b.eventually_fixed_signed_sites G cube φ q f hf c power] with k offered
  intro n r R w ξ ec T
  obtain ⟨geo,checks⟩ := offered
  refine ⟨geo,?_⟩
  intro size ord common chart prime alg reader small L positive valuation entry total ext site u
  have sameLink : b.physical.link n = link ξ (R+1) n := by
    dsimp only [R,ξ]
    rw [(b.sizes (Nat.succ_pos k)).1]
    rfl
  let L' : Routing.WireLayout (R+1) r (b.physical.link n) :=
    ⟨L.three,L.width,L.header,fun e => by rw [sameLink]; exact L.fits e⟩
  have ready := (checks chart reader small L' positive valuation entry total ext).2.1
  exact ready.installedTicks site u

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalDeployedFrozenColumns.lean
section

/-! # Reference, accepting and rejected columns on the deployed signed site table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Evaluator RoutingISA.Pins RoutingISA.CompactMachine
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales ResiduePins ResidueIndex ResidueBox TeamSite
open RoutingISA.Transmission DiagonalResidueRAM ResidueEntryInput ResidueRates
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators
set_option maxRecDepth 7000
set_option maxHeartbeats 1600000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r rw pinWidth ec axes d : ℕ} {α ξ : ℝ} {K₀ : Type} [Field K₀]
    (cube : FixedCube K₀) (reader : ChosenReader chart (R+1) r rw rw rw pinWidth)

local notation3 (prettyPrint := false) "eval" => signedBody (cube.cubeID paid)
local notation3 (prettyPrint := false) "P" => (signedProgram (cube.cubeID paid)).program
local notation "lib" => siteLibrary SparseExterior.driver
local notation "marker" => fun _ : Fin 8 => some false
local notation3 (prettyPrint := false) "physical" => cube.signedSiteProgram paid
local notation3 (prettyPrint := false) "freeLen" => freeWidth (cube.signedSiteProgram paid) α 32 64 r rw (k+1)
local notation3 (prettyPrint := false) "ell" => link ξ (R+1) (k+1)

variable (geo : Scale (cube.signedSiteProgram paid) ((withStartup (signedBody (cube.cubeID paid))).slots+1)
    64 32 α ξ r (k+1) R rw ec)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth

variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=TeamScales.link ξ (R+1) (k+1)) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+freeWidth (cube.signedSiteProgram paid) α 32 64 r rw (k+1)))
        (cube.signedSiteProgram paid) geo.fits ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=TeamScales.link ξ (R+1) (k+1)) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+freeWidth (cube.signedSiteProgram paid) α 32 64 r rw (k+1))) (cube.signedSiteProgram paid) geo.fits
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (L : Routing.WireLayout (R+1) r (TeamScales.link ξ (R+1) (k+1)))
    {reserve o field : ℕ} (sourceTable : Table (Fin reserve ⊕ Fin 0) o field)
    (task : SignedTaskArena.Layout)

local notation "tiles" => GridHosts.tileCount axes d
local notation "boxCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "bodyCap" => BottomGridBank.bodyBudget boxCap
local notation "H₀" => headerFactor*logWidth r (k+1)
local notation "dB" => seedDescriptionWidth (k+1) r axes d H₀ bodyCap
local notation3 (prettyPrint := false) "arena" => reader.startupArenaWith (n:=k+1) (reg:=64) physical freeLen ell L.header
local notation3 (prettyPrint := false) "dir" => freeDirectory R r (arena).literal ell tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) dB
local notation3 (prettyPrint := false) "reservedGap" => 7*(Directory.Layout.candidates dir)
local notation3 (prettyPrint := false) "base₀" => StartupArena.next arena+reservedGap
local notation3 (prettyPrint := false) "origin₀" => Allocation.dest base₀ reserve (Table.size sourceTable) o field
local notation3 (prettyPrint := false) "queryCount" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth rw (paid.Entry ⊕ ι))
local notation3 (prettyPrint := false) "guessCount" => Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
  (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
local notation3 (prettyPrint := false) "routeFields" => routingExtension (signedBudgetWords rw (exterior ξ r (k+1)))
  dir origin₀ task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "selectedPlace" u => reader.frozenTaskPlacement task arena u routeFields
local notation3 (prettyPrint := false) "pinnedFields" u => CubeHeaderInstall.pinFields (selectedPlace u).extension
  (Allocation.stop base₀ reserve (Table.size sourceTable) o field rw) task.cube.header.d (task.cube.n+1)
  (task.cube.h*task.cube.b) task.cube.header.blocks reserve
  (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
local notation3 (prettyPrint := false) "offset₀" => StartupArena.literal arena/4
local notation3 (prettyPrint := false) "stripeLen" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve sourceTable.size o field*rw) r
local notation3 (prettyPrint := false) "fields₀" u => Allocation.fields (pinnedFields u) base₀ reserve sourceTable.size o field offset₀ stripeLen
local notation3 (prettyPrint := false) "packets₀" => fun u : Fin (R+1) => reader.packetAt (ReaderPlacement.inArena arena
  (selectedPlace u).valuation (selectedPlace u).entry (selectedPlace u).totals (fields₀ u))
local notation3 (prettyPrint := false) "blank" => TimedProcessor.scaleData P lib marker geo
  (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => false) (fun _ _ _ => false)
local notation3 (prettyPrint := false) "adOff" => adviceOffsetWith physical r 32 64 rw (k+1)
local notation3 (prettyPrint := false) "live" j => (boxPinCodec (pairedTableParameters (k+1) s) reader.rankFits reader.boxFits).encode j
local notation3 (prettyPrint := false) "mac" => TeamSiteEvents.macros (w:=rw) lib ((k+1)^25+1)

/-- Every column of the fixed deployed tape uses the reference reader and the
specified traffic budget, even when the exterior supplies a malformed header. -/
theorem ChosenReader.deployedFrozenColumns
    (mode : AllocatedPacketModes eval lib marker geo L.header reader.packetBitCount packets₀)
    (ok : AllocatedPacketReady eval lib marker geo L.header reader.packetBitCount packets₀)
    (bad : AllocatedPacketRejects eval lib marker geo L.header reader.packetBitCount packets₀) :
    let T := reader.deployedFrozenSites physical P blank geo.fits W pos sites edges ports copies bundles
      headerFactor L sourceTable task (exterior ξ r (k+1))
    let sewn := SewnTape.wiring (k:=k) (regs:=64) (w:=rw) (ec:=ec) (width:=rw+1) physical geo.fits
      (T.enrichedFree physical P (k+1) ec ell) indexWidth
    let args := fun u => (arena).unitAddresses adOff (packets₀ u)
    (∀ u, let ad := args u
      ad.Fitted sewn u (packets₀ u) (T.publicWords u) adOff ∧
      packetUnitBudget ad.advice.count rw (sewn.transferFrame u ad.header ad.dst)
        (sewn.pinLayout u ad.ibase ad.hbase ad.starbase) ≤ T.limit.val) ∧
    ∀ j : Index (Fin (Module.finrank (ZMod C.p) chart.E)) (Fin (pairedTableParameters (k+1) s)) (chart.pinRadius (R+1) r),
      signedContraction sewn.slot (live j) = (if (live j)=(live reader.star) then 1 else 0)+
        ∑ ext, ∏ u, positiveMaskedNativeValue sewn eval mac T.publicWords T.registers args (live j)
          T.limit.val T.burst.val ((k+1)^25) ext u ∧
      ∀ ext, ¬ PositiveExterior sewn args (live j) rw ext →
        (∏ u, positiveMaskedNativeValue sewn eval mac T.publicWords T.registers args (live j)
          T.limit.val T.burst.val ((k+1)^25) ext u)=0 := by
  exact reader.frozenTask_columns cube geo W pos sites edges ports copies bundles headerFactor
    (fun u => (selectedPlace u).valuation) (fun u => (selectedPlace u).entry) (fun u => (selectedPlace u).totals)
    (fun u => pinnedFields u) L sourceTable (signedBootStripe (freeStartWith physical r 32 64 rw (k+1)))
    (fun _ => []) reservedGap task origin₀ queryCount guessCount reader.gates mode ok bad

/-- The budget for all charts at the chosen length applies to the real
installed literal, including its complete gate stripe and the team-specific
reserved scalar and reader locations. -/
theorem ChosenReader.deployedFrozenMeter (meter : reader.FrozenBootMeter cube geo L) :
    let T := reader.deployedFrozenSites physical P blank geo.fits W pos sites edges ports copies bundles
      headerFactor L sourceTable task (exterior ξ r (k+1))
    let wire := wiringWith physical P T indexWidth ell (k+1) ec geo.fits
    ∀ u, let ad := (arena).unitAddresses adOff (packets₀ u)
      packetUnitBudget ad.advice.count rw (wire.transferFrame u ad.header ad.dst)
        (wire.pinLayout u ad.ibase ad.hbase ad.starbase) ≤ T.limit.val := by
  intro T wire u
  exact meter (fun v => (selectedPlace v).valuation) (fun v => (selectedPlace v).entry)
    (fun v => (selectedPlace v).totals) (fun v => fields₀ v) T u

section SelectedTask

variable [NeZero D] {schedule : Normalized.SiteSchedule paid} {extra E degree Q A B j : ℕ}
    {epoch : EpochScales schedule (cube.pred+1) extra} (sched : JointSchedule.{0} epoch (E+1) degree Q A B j)

/-- The same startup bound on the actual header overlay of the chosen frozen
task. This spells the installed extension in signed-profile coordinates so
the owner and reader checks use their own physical addresses. -/
theorem ChosenReader.selectedFrozenMeter (dirs : SignedTaskArena.GeometryDirectories)
    (meter : reader.FrozenBootMeter cube geo L) :
    let ar := sched.frozenSignedTask cube (k+1) k s headerFactor arena dir reserve sourceTable.size o field dirs
    let T := reader.deployedFrozenSites physical P blank geo.fits W pos sites edges ports copies bundles
      headerFactor L sourceTable ar (exterior ξ r (k+1))
    let wire := wiringWith physical P T indexWidth ell (k+1) ec geo.fits
    let raw := SignedTaskArena.rawAddress arena ar.cube.header.profile ar.cube.n ar.cube.header.d ar.cube.header.cap
    let ext := fun u : Fin (R+1) => signedProfileExtension ar (signedBudgetWords rw (exterior ξ r (k+1)))
      dir origin₀ ar.cube.cables ar.cube.cells raw u.val rw base₀ reserve sourceTable.size o field offset₀ stripeLen
    ∀ u, let ref := reader.nativePacket (ar.valuation rw) (ar.entry rw queryCount guessCount reader.gates)
          (arena).ibase (arena).hbase ar.tallyBits (ext u)
      let ad := (arena).unitAddresses adOff ref
      packetUnitBudget ad.advice.count rw (wire.transferFrame u ad.header ad.dst)
        (wire.pinLayout u ad.ibase ad.hbase ad.starbase) ≤ T.limit.val := by
  intro ar T wire raw ext u
  exact meter (fun _ => ar.valuation rw) (fun _ => ar.entry rw queryCount guessCount reader.gates)
    (fun _ => ar.tallyBits) ext T u

end SelectedTask

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenPublicationOperands.lean
section

/-! # The actual ordinary, extended and budget fields at a deployed signed profile -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM TeamContraction.ProcessorSlots Packing.RoutingOutputs PackedHistoryCircuit

/-- The ordinary task bank installs its complete route bank, demand-base
operand, and three initial geometry fields at the addresses used by the
signed native pin publisher. -/
theorem Layout.ordinary_routed {w : ℕ} (task : Layout) (a : StartupArena)
    (origin plan entry query gates : ℕ) (old : Arg → Word w) :
    let ordinary := task.ordinary a origin plan entry query gates old
    ordinary=core (withDemandBase (task.routeBank a.frame ordinary) a.next) origin task.cube.cables task.cube.cells := by
  intro ordinary
  funext j
  fin_cases j <;> rfl

end RoutingISA.SignedTaskArena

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
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
local notation "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)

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

local notation "tiles" => GridHosts.tileCount axes d
local notation "capacity" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "desc" => seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget capacity)
local notation3 (prettyPrint := false) "A₀" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local notation "dir" => freeDirectory R r (StartupArena.literal A₀) link tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) desc
local notation "gap" => 7*(Directory.Layout.candidates dir)
local notation "fresh" => StartupArena.next A₀+gap
local notation "origin" => Allocation.dest fresh reserve (Table.size t) o field
local notation "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth rw (paid.Entry ⊕ ι))
local notation "guesses" => Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
  (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
local notation3 (prettyPrint := false) "ordinary" => SignedTaskArena.withOrdinary S (fun _ => task) A₀
  (fun _ => origin) (fun _ => 0) (fun _ => query) (fun _ => guesses) (fun _ => reader.gates)
local notation3 (prettyPrint := false) "routed" => routingExtension (signedBudgetWords rw exteriorBudget)
  dir origin task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "places" u => reader.frozenTaskPlacement task A₀ u routed
local notation3 (prettyPrint := false) "pinned" u => CubeHeaderInstall.pinFields (places u).extension
  (Allocation.stop fresh reserve (Table.size t) o field rw) task.cube.header.d (task.cube.n+1)
  (task.cube.h*task.cube.b) task.cube.header.blocks reserve
  (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)


local notation "off" => StartupArena.literal A₀/4
local notation "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
local notation3 (prettyPrint := false) "sitePlace" => fun u : Fin (R+1) => ReaderPlacement.inArena A₀
  (places u).valuation (places u).entry (places u).totals (Allocation.fields (pinned u) fresh reserve (Table.size t) o field off ell)
local notation3 (prettyPrint := false) "deployed" => reader.deployedFrozenSites physical P S fit W pos sites edges ports
  copies bundles headerFactor L t task exteriorBudget

open Packing.RoutingOutputs CubeHeaderInstall

/-- Every real processor starts its signed publisher with the seven-word
demand destination and profile controls in the actual public argument bank.
Its stored budget is the same integral bound tested by the team scheduler. -/
theorem ChosenReader.deployedFrozenSites_publication (u : Fin (R+1)) (Xfit : exteriorBudget<2^rw) :
    let slot := adviceOffsetWith physical r 32 64 rw (k+1)
    let packet := reader.packetAt (sitePlace u)
    let B := (A₀).operands u slot packet
    let raw := SignedTaskArena.rawAddress A₀ task.cube.header.profile task.cube.n task.cube.header.d task.cube.header.cap
    let G := wiringWith physical P deployed indexWidth link (k+1) ec fit
    let args := (A₀).unitAddresses slot packet
    let f := G.transferFrame u args.header args.dst
    (deployed).publicWords u=B.bank (core (withDemandBase (task.routeBank (A₀).frame ((ordinary).publicWords u)) (A₀).next)
      origin task.cube.cables task.cube.cells) ∧
    packet.extension=signedProfileExtension task (signedBudgetWords rw exteriorBudget) dir origin task.cube.cables
      task.cube.cells raw u.val rw fresh reserve (Table.size t) o field off ell ∧
    (routingExtension (task.extension raw u.val rw (signedBudgetWords rw exteriorBudget)) dir origin task.cube.cables task.cube.cells 0).val=exteriorBudget ∧
    (dir).teams=B.layout.teams ∧ (dir).processors=B.layout.processors ∧ (dir).literal=B.layout.literal ∧ (dir).link=B.layout.link ∧
    f.dst=(A₀).broadcastBase ∧ f.teams=R+1 := by
  intro slot packet B raw G args f
  refine ⟨?_,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · change (reader.siteOperandsWith physical P ordinary sitePlace fit L.header u).bank ((ordinary).publicWords u)=_
    have op := reader.siteOperands_arenaWith physical P ordinary fit
      (fun v => (places v).valuation) (fun v => (places v).entry) (fun v => (places v).totals)
      (fun v => Allocation.fields (pinned v) fresh reserve (Table.size t) o field off ell) L u
    rw [op]
    exact congrArg B.bank (task.ordinary_routed A₀ origin 0 query guesses reader.gates (S.publicWords u))
  · apply reader.deployedFrozenSites_fields
  · exact signedBudgetWords_routed task dir raw u.val rw origin task.cube.cables task.cube.cells exteriorBudget Xfit

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalDeployedOriginalPacket.lean
section

/-! # The actual signed verifier body at its receiving team -/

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

set_option quotPrecheck false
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
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
local notation "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)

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

local notation "tiles" => GridHosts.tileCount axes d
local notation "capacity" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "desc" => seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget capacity)
local notation3 (prettyPrint := false) "A₀" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local notation "dir" => freeDirectory R r (StartupArena.literal A₀) link tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) desc
local notation "gap" => 7*(Directory.Layout.candidates dir)
local notation "fresh" => StartupArena.next A₀+gap
local notation "origin" => Allocation.dest fresh reserve (Table.size t) o field
local notation "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth rw (paid.Entry ⊕ ι))
local notation "guesses" => Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
  (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
local notation3 (prettyPrint := false) "ordinary" => SignedTaskArena.withOrdinary S (fun _ => task) A₀
  (fun _ => origin) (fun _ => 0) (fun _ => query) (fun _ => guesses) (fun _ => reader.gates)
local notation3 (prettyPrint := false) "routed" => routingExtension (signedBudgetWords rw exteriorBudget)
  dir origin task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "places" u => reader.frozenTaskPlacement task A₀ u routed
local notation3 (prettyPrint := false) "pinned" u => CubeHeaderInstall.pinFields (places u).extension
  (Allocation.stop fresh reserve (Table.size t) o field rw) task.cube.header.d (task.cube.n+1)
  (task.cube.h*task.cube.b) task.cube.header.blocks reserve
  (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
local notation "first" => freeStartWith physical r 32 64 rw (k+1)

local notation "H₀" => headerFactor*logWidth r (k+1)
local notation "bodyCap" => BottomGridBank.bodyBudget capacity
local notation "off" => (A₀).literal/4
local notation "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
local notation "st" => Allocation.stripe fresh reserve (Table.size t) o field off ell
local notation3 (prettyPrint := false) "installed" => reader.deployedFrozenSites physical P S fit W pos sites edges ports
  copies bundles headerFactor L t task exteriorBudget
local notation3 (prettyPrint := false) "wired" => wiringWith physical P installed indexWidth link (k+1) ec fit
local notation3 (prettyPrint := false) "factors" => W.seedLiteralFactors pos (ParseTable.signedLiteralCode ord)
  sites edges ports copies bundles

open CellPacketGeometry.History.Native CellSparse.Packet Packing.Inherited Packing.CellAddresses
open Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.BottomReports DiagonalTallyCellReports

variable {siteCap edgeCap portCap levels keyWidth liveCount gx : ℕ} {Port X O : Type}
    [Fintype Port] [Fintype X] {pw : Port → ℕ}
    (N : Network D Port pw) (cell : N.Site → Fin task.cube.cells) (state : N.Site → Site)
    (sid : N.Site ↪ Fin siteCap) (edgeID : N.Edge ↪ Fin edgeCap) (portID : Port ↪ Fin portCap)
    (F : Fields siteCap edgeCap portCap task.cube.cells levels keyWidth rw X) (x : X → Bool)
    (boxes : Fin siteCap → List (Source.Box O)) (idRow : Fin (bundles*GridHosts.tileCount axes d) → Fin siteCap)
    (host : Fin (bundles*GridHosts.tileCount axes d) → N.Site) (live : Fin liveCount → Port)
    (digits : ℕ) (before placed : ℕ → ℕ)
local notation3 (prettyPrint := false) "pl" => RoutingOutputs.privateLayout (A₀).frame origin edgeCap task.cube.cells
  (bundles*tiles) desc ((k+1)^2)
local notation3 (prettyPrint := false) "sourceWord" j => ParseBatchSort.value (fun bit =>
  (SignedFields.frame F boxes idRow task.cube.cellBank task.cube.cellStride ((k+1)^2) desc gx digits).eval x (.inr j,bit))

/-- On the installed signed reader, every occupied report entry authenticates
the meaningful header and body bytes of the original verifier at the numeric
address in its emitted descriptor. This is a statement on the delivered
team history, prior to any private call or passing test. -/
theorem ChosenReader.deployedFrozenSites_originalBody (pin : Fin indexWidth → Bool) (wire : Exterior R r link → Bool)
    (lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (runs : Fin (R+1) → TeamHistory rw) (ib hb sb : Fin (R+1) → ℕ)
    (represented : Represents N cell (fun v => (state v).size) sid edgeID portID F x)
    (codes : ∀ c, (F.cells c).val=c.val)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c<2^rw)
    (hostRows : ∀ j, idRow j = sid (host j))
    (picture : RoutingOutputs.Image F (sid ∘ host) (portID ∘ live) x origin before)
    (placement : (pl).Image before (bundles*tiles) placed) (placeFit : (pl).Fits rw before)
    (delivery : ReturnedDelivery wired pin wire L dir (Directory.ISA.placement placed (pl).raw) lp owner task.cube.cellBank task.cube.cellStride runs
      (fun u => Wiring.pinLayout wired u (ib u) (hb u) (sb u)))
    (room : JointRoom dir (freeStartWith physical r 32 64 rw (k+1)) a (signedBootStripe first) st)
    (tailPos : 0 < (dir).literal/2) (short : desc ≤ (dir).literal/2)
    (totalPositions : (bundles*tiles)*desc ≤ (R+1)*r*((dir).literal/2))
    (j : Fin (bundles*tiles))
    (address : CellPacketGeometry.History.opaquePointer (fun c => task.cube.cellBank+c*task.cube.cellStride) (fun c => before ((pl).supplied+c))
      ((pl).owner before) ((k+1)^2) desc j < 2^rw)
    (layout : ReportLayout) (headerWidth : layout.fieldWidth=H₀) (bodyWidth : layout.bodyCap=bodyCap)
    (b : ReportBundle) (siteSlot : b.header.siteSlot = sourceWord j)
    (body : b.factors = factors j)
    (sidecar : b.positions = W.seedPositions pos (ParseTable.signedLiteralCode ord) sites edges ports
      (gridOrder (finProdFinEquiv.symm j).2)) :
    CellSparse.Packet.Source.Delivered (description:=desc) (readings (runs (owner (cell (host j)).val)).history.val.2.2)
      (sourceWord j) H₀ (factors j) := by
  have receipt := reader.frozenSignedData_reportReceipt physical P ordinary fit W pos sites edges ports copies bundles headerFactor
    (fun u => (places u).valuation) (fun u => (places u).entry) (fun u => (places u).totals)
    (fun u => pinned u) L t (signedBootStripe first) (fun _ => []) gap N cell state sid edgeID portID F x boxes idRow
    host live (A₀).frame origin task.cube.cellBank task.cube.cellStride ((k+1)^2) digits before placed
    pin wire lp owner runs ib hb sb represented codes sizeFit hostRows picture placement placeFit delivery room tailPos short
    totalPositions j address layout headerWidth bodyWidth b siteSlot body sidecar
  intro bit meaningful
  have actual := receipt bit
  rw [siteSlot,body,headerWidth,bodyWidth] at actual
  have bound : (CellSparse.Packet.Source.boxBody (factors j)).length ≤ bodyCap :=
    W.seedBody_room pos (ParseTable.signedLiteralCode ord) sites edges ports _ _ _
  simp only [CellSparse.Packet.Source.siteData,List.length_append,List.length_ofFn] at meaningful
  simpa only [CellSparse.Packet.Source.siteWithTally,ite_eq_left (by omega : bit.val<H₀+bodyCap)] using actual

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalDeployedOriginalMarked.lean
section

/-! # The complete original report at its routed and published addresses -/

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

set_option quotPrecheck false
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
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
local notation "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)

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

local notation "tiles" => GridHosts.tileCount axes d
local notation "capacity" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "desc" => seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget capacity)
local notation3 (prettyPrint := false) "A₀" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local notation "dir" => freeDirectory R r (StartupArena.literal A₀) link tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) desc
local notation "gap" => 7*(Directory.Layout.candidates dir)
local notation "fresh" => StartupArena.next A₀+gap
local notation "origin" => Allocation.dest fresh reserve (Table.size t) o field
local notation "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth rw (paid.Entry ⊕ ι))
local notation "guesses" => Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
  (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
local notation3 (prettyPrint := false) "ordinary" => SignedTaskArena.withOrdinary S (fun _ => task) A₀
  (fun _ => origin) (fun _ => 0) (fun _ => query) (fun _ => guesses) (fun _ => reader.gates)
local notation3 (prettyPrint := false) "routed" => routingExtension (signedBudgetWords rw exteriorBudget)
  dir origin task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "places" u => reader.frozenTaskPlacement task A₀ u routed
local notation3 (prettyPrint := false) "pinned" u => CubeHeaderInstall.pinFields (places u).extension
  (Allocation.stop fresh reserve (Table.size t) o field rw) task.cube.header.d (task.cube.n+1)
  (task.cube.h*task.cube.b) task.cube.header.blocks reserve
  (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
local notation "first" => freeStartWith physical r 32 64 rw (k+1)

local notation "H₀" => headerFactor*logWidth r (k+1)
local notation "bodyCap" => BottomGridBank.bodyBudget capacity
local notation "off" => (A₀).literal/4
local notation "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
local notation "st" => Allocation.stripe fresh reserve (Table.size t) o field off ell
local notation3 (prettyPrint := false) "installed" => reader.deployedFrozenSites physical P S fit W pos sites edges ports
  copies bundles headerFactor L t task exteriorBudget
local notation3 (prettyPrint := false) "wired" => wiringWith physical P installed indexWidth link (k+1) ec fit
local notation3 (prettyPrint := false) "factors" => W.seedLiteralFactors pos (ParseTable.signedLiteralCode ord)
  sites edges ports copies bundles

open CellPacketGeometry.History.Native CellSparse.Packet Packing.Inherited Packing.CellAddresses
open Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.BottomReports DiagonalTallyCellReports

local notation3 (prettyPrint := false) "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord)
  sites edges ports copies bundles H₀
local notation3 (prettyPrint := false) "routeSlot[" pp "," j "]" =>
  task.cube.cellBank+(pp j).1*task.cube.cellStride+(pp j).2

/-- The chosen receiving team reads each literal bit at the address assigned by
the returned routing run. The placement can come from any completed route. -/
theorem ChosenReader.deployedFrozenSites_receivedBits (pin : Fin indexWidth → Bool) (wire : Exterior R r link → Bool)
    (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (runs : Fin (R+1) → TeamHistory rw)
    (ib hb sb : Fin (R+1) → ℕ)
    (delivery : ReturnedDelivery wired pin wire L dir pp lp owner task.cube.cellBank task.cube.cellStride runs
      (fun u => Wiring.pinLayout wired u (ib u) (hb u) (sb u)))
    (room : JointRoom dir (freeStartWith physical r 32 64 rw (k+1)) a (signedBootStripe first) st)
    (tailPos : 0 < (dir).literal/2) (short : desc ≤ (dir).literal/2)
    (totalPositions : (bundles*tiles)*desc ≤ (R+1)*r*((dir).literal/2))
    (j : Fin (bundles*tiles))
    (bit : Fin desc) :
    readings (runs (owner (pp j).1)).history.val.2.2 (routeSlot[pp,j]+bit.val) =
      (strings j bit).toNat := by
  let place := fun u : Fin (R+1) => ReaderPlacement.inArena A₀ (places u).valuation (places u).entry
    (places u).totals (Allocation.fields (pinned u) fresh reserve (Table.size t) o field off ell)
  let base := (ordinary).withOperands (reader.siteOperandsWith physical P ordinary place fit L.header)
  let packets := fun u : Fin (R+1) => reader.packetAt (place u)
  let geometryBits := fun _ : Fin (R+1) => GeometryAdvice.serialized
    (GeometryAdvice.packet (w:=rw) fresh (Allocation.packed fresh reserve (Table.size t) o field rw) t
      (fun i => (A₀).broadcastBase+1+Fin.val i))
  have heard := joint_private_received_with physical P base dir packets (signedBootStripe first) st
    (fun _ => []) geometryBits strings fit pin wire L pp lp owner task.cube.cellBank task.cube.cellStride
    runs ib hb sb delivery room rfl tailPos short totalPositions j bit
  exact (congrArg Fin.val heard).trans (Nat.mod_eq_of_lt ((Bool.toNat_lt _).trans_le
    (Nat.one_lt_pow delivery.word.ne' (by decide : 1 < 2))))

local notation3 (prettyPrint := false) "template" => tapeTemplate (R:=R) (r:=r) (link:=link)
  (regs:=64) (w:=rw) (e:=ec) (width:=rw+1) (k:=k) (a:=tail) physical fit indexWidth
local notation3 (prettyPrint := false) "channels" => (groupedGridRows template axes d gridOrder pos copies).edge
local notation3 (prettyPrint := false) "groups" => (Equiv.refl (Fin tiles)).toEmbedding

/-- The returned private bytes are exactly the staged grid verifier with its
actual ordered tally positions, including the padding and the full suffix. -/
theorem ChosenReader.deployedFrozenSites_routedMarked (pin : Fin indexWidth → Bool) (wire : Exterior R r link → Bool)
    (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (runs : Fin (R+1) → TeamHistory rw)
    (ib hb sb : Fin (R+1) → ℕ)
    (delivery : ReturnedDelivery wired pin wire L dir pp lp owner task.cube.cellBank task.cube.cellStride runs
      (fun u => Wiring.pinLayout wired u (ib u) (hb u) (sb u)))
    (room : JointRoom dir (freeStartWith physical r 32 64 rw (k+1)) a (signedBootStripe first) st)
    (tailPos : 0 < (dir).literal/2) (short : desc ≤ (dir).literal/2)
    (totalPositions : (bundles*tiles)*desc ≤ (R+1)*r*((dir).literal/2))
    (j : Fin (bundles*tiles))
    (layout : ReportLayout)
    (headerWidth : layout.fieldWidth=H₀) (bodyWidth : layout.bodyCap=bodyCap)
    (boxBase copyCount : ℕ) (bank : ℕ → Bool) :
    (W.seedUseBundle pos (ParseTable.signedLiteralCode ord) sites edges ports channels groups
      (gridOrder (finProdFinEquiv.symm j).2) (routeSlot[pp,j]) boxBase copyCount bank).delivered
        layout desc (readings (runs (owner (pp j).1)).history.val.2.2) := by
  intro bit
  rw [headerWidth, bodyWidth]
  exact reader.deployedFrozenSites_receivedBits physical P S fit W pos sites edges ports copies bundles
    headerFactor L t task exteriorBudget pin wire pp lp owner runs ib hb sb delivery room tailPos short
    totalPositions j bit


variable {siteCap edgeCap portCap levels keyWidth liveCount gx : ℕ} {Port X O : Type}
    [Fintype Port] [Fintype X] {pw : Port → ℕ}
    (N : Network D Port pw) (cell : N.Site → Fin task.cube.cells) (state : N.Site → Site)
    (sid : N.Site ↪ Fin siteCap) (edgeID : N.Edge ↪ Fin edgeCap) (portID : Port ↪ Fin portCap)
    (F : Fields siteCap edgeCap portCap task.cube.cells levels keyWidth rw X) (x : X → Bool)
    (boxes : Fin siteCap → List (Source.Box O)) (idRow : Fin (bundles*GridHosts.tileCount axes d) → Fin siteCap)
    (host : Fin (bundles*GridHosts.tileCount axes d) → N.Site) (live : Fin liveCount → Port)
    (digits : ℕ) (before placed : ℕ → ℕ)
local notation3 (prettyPrint := false) "pl" => RoutingOutputs.privateLayout (A₀).frame origin edgeCap task.cube.cells
  (bundles*tiles) desc ((k+1)^2)
local notation3 (prettyPrint := false) "sourceWord" j => ParseBatchSort.value (fun bit =>
  (SignedFields.frame F boxes idRow task.cube.cellBank task.cube.cellStride ((k+1)^2) desc gx digits).eval x (.inr j,bit))

/-- On the installed signed reader, every occupied report entry authenticates
the entire marked packet at the signed pointer emitted for its host. The
meaningful verifier body is available on the same physical history. -/
theorem ChosenReader.deployedFrozenSites_originalMarked (pin : Fin indexWidth → Bool) (wire : Exterior R r link → Bool)
    (lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (runs : Fin (R+1) → TeamHistory rw) (ib hb sb : Fin (R+1) → ℕ)
    (represented : Represents N cell (fun v => (state v).size) sid edgeID portID F x)
    (codes : ∀ c, (F.cells c).val=c.val)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c<2^rw)
    (hostRows : ∀ j, idRow j = sid (host j))
    (picture : RoutingOutputs.Image F (sid ∘ host) (portID ∘ live) x origin before)
    (placement : (pl).Image before (bundles*tiles) placed) (placeFit : (pl).Fits rw before)
    (delivery : ReturnedDelivery wired pin wire L dir (Directory.ISA.placement placed (pl).raw) lp owner task.cube.cellBank task.cube.cellStride runs
      (fun u => Wiring.pinLayout wired u (ib u) (hb u) (sb u)))
    (room : JointRoom dir (freeStartWith physical r 32 64 rw (k+1)) a (signedBootStripe first) st)
    (tailPos : 0 < (dir).literal/2) (short : desc ≤ (dir).literal/2)
    (totalPositions : (bundles*tiles)*desc ≤ (R+1)*r*((dir).literal/2))
    (j : Fin (bundles*tiles))
    (address : CellPacketGeometry.History.opaquePointer (fun c => task.cube.cellBank+c*task.cube.cellStride) (fun c => before ((pl).supplied+c))
      ((pl).owner before) ((k+1)^2) desc j < 2^rw)
    (layout : ReportLayout) (headerWidth : layout.fieldWidth=H₀) (bodyWidth : layout.bodyCap=bodyCap)
    (b : ReportBundle) (siteSlot : b.header.siteSlot = sourceWord j)
    (body : b.factors = factors j)
    (sidecar : b.positions = W.seedPositions pos (ParseTable.signedLiteralCode ord) sites edges ports
      (gridOrder (finProdFinEquiv.symm j).2)) :
    b.delivered layout desc (readings (runs (owner (cell (host j)).val)).history.val.2.2) ∧
      CellSparse.Packet.Source.Delivered (description:=desc) (readings (runs (owner (cell (host j)).val)).history.val.2.2)
      (sourceWord j) H₀ (factors j) := by
  have receipt := reader.frozenSignedData_reportReceipt physical P ordinary fit W pos sites edges ports copies bundles headerFactor
    (fun u => (places u).valuation) (fun u => (places u).entry) (fun u => (places u).totals)
    (fun u => pinned u) L t (signedBootStripe first) (fun _ => []) gap N cell state sid edgeID portID F x boxes idRow
    host live (A₀).frame origin task.cube.cellBank task.cube.cellStride ((k+1)^2) digits before placed
    pin wire lp owner runs ib hb sb represented codes sizeFit hostRows picture placement placeFit delivery room tailPos short
    totalPositions j address layout headerWidth bodyWidth b siteSlot body sidecar
  exact ⟨receipt, reader.deployedFrozenSites_originalBody physical P S fit W pos sites edges ports copies bundles
    headerFactor L t task exteriorBudget N cell state sid edgeID portID F x boxes idRow host live digits before placed
    pin wire lp owner runs ib hb sb represented codes sizeFit hostRows picture placement placeFit delivery room
    tailPos short totalPositions j address layout headerWidth bodyWidth b siteSlot body sidecar⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenColumnsRealization.lean
section

/-! # Realization on the signed task's installed site and its original mean packets -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Branch Crossing Cover Shortening Shortening.Adaptive Packing Packing.DeckGrid Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace GridHosts TeamContraction ProcessorSlots TeamScales EnrichedOuter
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar BorderVNP.Epoch BorderVNP.Epoch.Round
open RoutingISA RoutingISA.Evaluator CompactMachine CellMacro.Generator ResiduePins ResidueIndex ResidueBox
open RoutingISA.Pins RoutingISA.Transmission GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamSite
open DiagonalResidueRAM ResidueEntryInput ResidueRates VPVNP.BurstRAM
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators
attribute [local instance] portFintype
set_option maxRecDepth 7500
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K K₀ : Type} [Field K] [Field K₀] {paid : PaidIdentity K D m}
    {schedule : SiteSchedule paid} (cube : FixedCube K₀) (φ : K₀ →+* K)
    {extra E deg Q₀ A B j cut : ℕ} (scales : EpochScales schedule (cube.pred+1) extra)
    (b : JointSchedule.{0} scales (E+1) deg Q₀ A B j)
    {R r k ec s copies T d header work pinWidth char : ℕ}
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) {C : CommonField paid (φ ∘ cube.table) char k s ord}
    (chart : AdvisedBranch C) [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    (reader : ChosenReader chart (R+1) r (b.physical.word (k+1)) (b.physical.word (k+1)) (b.physical.word (k+1)) pinWidth)
    (plan : SeedPlan schedule (k+1) r d T copies header work)

local notation "wordSize" => b.physical.word (k+1)
local notation "alpha₀" => scales.α
local notation "rate₀" => ((scales.τ:ℝ)/5)
local notation "axes₀" => Fintype.card (Cube D)
local notation "bundles" => (fan schedule)^T
local notation "headerFactor" => header
local notation3 (prettyPrint := false) "eval" => signedBody (cube.cubeID paid)
local notation3 (prettyPrint := false) "P" => (signedProgram (cube.cubeID paid)).program
local notation "lib" => siteLibrary SparseExterior.driver
local notation "marker" => fun _ : Fin 8 => some false
local notation3 (prettyPrint := false) "physical" => cube.signedSiteProgram paid
local notation3 (prettyPrint := false) "freeLen" => freeWidth (cube.signedSiteProgram paid) alpha₀ 32 64 r wordSize (k+1)
local notation3 (prettyPrint := false) "ell" => link rate₀ (R+1) (k+1)

variable (geo : Scale (cube.signedSiteProgram paid) ((withStartup (signedBody (cube.cubeID paid))).slots+1)
    64 32 scales.α ((scales.τ:ℝ)/5) r (k+1) R (b.physical.word (k+1)) ec)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth

variable {gridOrder : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=TeamScales.link ((scales.τ:ℝ)/5) (R+1) (k+1)) (regs:=64) (w:=(b.physical.word (k+1))) (e:=ec) (width:=(b.physical.word (k+1))+1)
        (k:=k) (a:=setupWidth ((b.physical.word (k+1))+1) (k+1)+(prefixCapacity r 32 64 (b.physical.word (k+1)) (k+1)+1+freeWidth (cube.signedSiteProgram paid) scales.α 32 64 r (b.physical.word (k+1)) (k+1)))
        (cube.signedSiteProgram paid) geo.fits ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D (Fintype.card (Cube D)) d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=TeamScales.link ((scales.τ:ℝ)/5) (R+1) (k+1)) (regs:=64) (w:=(b.physical.word (k+1))) (e:=ec) (width:=(b.physical.word (k+1))+1)
      (k:=k) (a:=setupWidth ((b.physical.word (k+1))+1) (k+1)+(prefixCapacity r 32 64 (b.physical.word (k+1)) (k+1)+1+freeWidth (cube.signedSiteProgram paid) scales.α 32 64 r (b.physical.word (k+1)) (k+1))) (cube.signedSiteProgram paid) geo.fits
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (L : Routing.WireLayout (R+1) r (TeamScales.link ((scales.τ:ℝ)/5) (R+1) (k+1)))
    {reserve o field : ℕ} (sourceTable : Table (Fin reserve ⊕ Fin 0) o field)
    (task : SignedTaskArena.Layout)
    (seedTable : (seedBundle (tapeTemplate (R:=R) (r:=r) (link:=TeamScales.link ((scales.τ:ℝ)/5) (R+1) (k+1)) (regs:=64) (w:=(b.physical.word (k+1))) (e:=ec) (width:=(b.physical.word (k+1))+1)
      (k:=k) (a:=setupWidth ((b.physical.word (k+1))+1) (k+1)+(prefixCapacity r 32 64 (b.physical.word (k+1)) (k+1)+1+freeWidth (cube.signedSiteProgram paid) scales.α 32 64 r (b.physical.word (k+1)) (k+1)))
      (cube.signedSiteProgram paid) geo.fits ((pairedTableParameters (k+1) s+2)*pinWidth))
      (Fintype.card (Cube D)) d gridOrder pos copies).Tables K) {σ : Type} [Fintype σ] (input : σ → Bool)
    (count : (fan schedule)^T*copies=R+1)

local notation "tiles" => GridHosts.tileCount axes₀ d
local notation "boxCap" => seedBoxCapacity (k+1) r axes₀ d (Fintype.card (Direction axes₀))
local notation "bodyCap" => BottomGridBank.bodyBudget boxCap
local notation "H₀" => headerFactor*logWidth r (k+1)
local notation "dB" => seedDescriptionWidth (k+1) r axes₀ d H₀ bodyCap
local notation3 (prettyPrint := false) "arena" => reader.startupArenaWith (n:=k+1) (reg:=64) physical freeLen ell L.header
local notation3 (prettyPrint := false) "dir" => freeDirectory R r (arena).literal ell tiles
  (GridHosts.inputBlockWidth r (k+1) axes₀ d) (bundles*tiles) dB
local notation3 (prettyPrint := false) "reservedGap" => 7*(Directory.Layout.candidates dir)
local notation3 (prettyPrint := false) "base₀" => StartupArena.next arena+reservedGap
local notation3 (prettyPrint := false) "origin₀" => Allocation.dest base₀ reserve (Table.size sourceTable) o field
local notation3 (prettyPrint := false) "queryCount" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth wordSize (paid.Entry ⊕ (TableEntry cube.pred cube.b cube.h cube.copies cube.width)))
local notation3 (prettyPrint := false) "guessCount" => Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
  (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
local notation3 (prettyPrint := false) "routeFields" => routingExtension (signedBudgetWords wordSize (exterior rate₀ r (k+1)))
  dir origin₀ task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "selectedPlace" u => reader.frozenTaskPlacement task arena u routeFields
local notation3 (prettyPrint := false) "pinnedFields" u => CubeHeaderInstall.pinFields (selectedPlace u).extension
  (Allocation.stop base₀ reserve (Table.size sourceTable) o field wordSize) task.cube.header.d (task.cube.n+1)
  (task.cube.h*task.cube.b) task.cube.header.blocks reserve
  (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
local notation3 (prettyPrint := false) "offset₀" => StartupArena.literal arena/4
local notation3 (prettyPrint := false) "stripeLen" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve sourceTable.size o field*wordSize) r
local notation3 (prettyPrint := false) "fields₀" u => Allocation.fields (pinnedFields u) base₀ reserve sourceTable.size o field offset₀ stripeLen
local notation3 (prettyPrint := false) "packets₀" => fun u : Fin (R+1) => reader.packetAt (ReaderPlacement.inArena arena
  (selectedPlace u).valuation (selectedPlace u).entry (selectedPlace u).totals (fields₀ u))
local notation3 (prettyPrint := false) "blank" => TimedProcessor.scaleData P lib marker geo
  (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => false) (fun _ _ _ => false)
local notation3 (prettyPrint := false) "adOff" => adviceOffsetWith physical r 32 64 wordSize (k+1)
local notation3 (prettyPrint := false) "live" j => (boxPinCodec (pairedTableParameters (k+1) s) reader.rankFits reader.boxFits).encode j
local notation3 (prettyPrint := false) "mac" => TeamSiteEvents.macros (w:=wordSize) lib ((k+1)^25+1)


local notation3 (prettyPrint := false) "deployed" => reader.deployedFrozenSites physical P blank geo.fits W pos sites edges ports copies bundles
  headerFactor L sourceTable task (exterior rate₀ r (k+1))
local notation3 (prettyPrint := false) "G₀" => tapeTemplate (r:=r) (R:=R) (link:=ell) (regs:=64) (w:=wordSize)
  (e:=ec) (width:=wordSize+1) (k:=k) (a:=setupWidth (wordSize+1) (k+1)+(prefixCapacity r 32 64 wordSize (k+1)+1+freeLen))
  physical geo.fits indexWidth
local notation3 (prettyPrint := false) "tag" => ParseTable.signedLiteralCode ord
local notation3 (prettyPrint := false) "words" => (plan.execute G₀ gridOrder pos σ).choose.eval input
local notation3 (prettyPrint := false) "leaf" => plan.frozenLeaf G₀ gridOrder pos W tag sites edges ports seedTable input
local notation3 (prettyPrint := false) "addresses" => fun u => (arena).unitAddresses adOff (packets₀ u)

/-- Supply actual live runs on the fixed original verifier. The reference contribution,
failed-exterior cancellation, all bounds, the ordered routed packet family, and its
block count are derived from the same deployed site and signed seed. -/
noncomputable def deployedRealizationOfRuns
    (length : LengthBudget b cut (k+1)) (room : ReaderTallyInputsAt cube b (k+1))
    (batch : r = stretch b.ρ (k+1)) (candidate : s = stretch b.σ (k+1)) (groups : R = b.physical.teamsPred (k+1))
    (depthEq : d+1 = CoverScale.initialDepth (Cube D) r (k+1)) (time : T = epochs scales.τ (k+1))
    (small : 1+initialMass (D:=D) (k+1) r d copies header ≤ TeamScales.width (k+1) (1/2:ℝ))
    (calibrated : plan.SignedLabelRows count ell (cube.pred+1) alpha₀ rate₀)
    (lit : (G₀).program.length+(TeamContraction.cutWidth (k+1)+
      (setupWidth (wordSize+1) (k+1)+(prefixCapacity r 32 64 wordSize (k+1)+1+freeLen))) = literal alpha₀ (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet alpha₀ (k+1)) (hp : (fieldSewParams G₀ axes₀ d).Valid)
    {cells : ℕ} (number : (Cube D → Deck (depth schedule (d+1) T+1)) ≃ Fin cells)
    (mode : AllocatedPacketModes eval lib marker geo L.header reader.packetBitCount packets₀)
    (ok : AllocatedPacketReady eval lib marker geo L.header reader.packetBitCount packets₀)
    (bad : AllocatedPacketRejects eval lib marker geo L.header reader.packetBitCount packets₀) :=
  let columns := reader.deployedFrozenColumns cube geo W pos sites edges ports copies bundles headerFactor L sourceTable task mode ok bad
  plan.realizationOfFrozenPacketRuns cube φ scales b ord chart reader physical P geo.fits deployed W pos tag sites edges ports
    seedTable input count length room batch candidate groups depthEq time small calibrated lit hd hp number task.p.privateGap
    addresses mac (fun j => (columns.2 j).1) (fun j ext => (columns.2 j).2 ext)

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarDeployment.lean
section

/-! # The physical signed deployment on the selected calendar -/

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

local notation "n₁" => l+1
local notation "r₁" => stretch b.ρ (l+1)
local notation "size₁" => stretch b.σ (l+1)
local notation "R₁" => b.physical.teamsPred (l+1)
local notation "w₁" => b.physical.word (l+1)
local notation "ξ₁" => (scales.τ:ℝ)/5
local notation "ℓ₁" => TeamScales.link (ξ₁) (R₁+1) (l+1)
local notation "ec₁" => Wires.sortExponent (block (ξ₁) (l+1))
local notation "budget₁" => adv (adviceScale b.σ b.ρ (l+1))
local notation "pins₁" => (pairedTableParameters (l+1) (size₁)+2)*(budget₁+6)
local notation "d₁" => CoverScale.initialDepth (Cube D) (r₁) (l+1)-1
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes (d₁)
local notation3 (prettyPrint := false) "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
local notation3 (prettyPrint := false) "geo₁" => cal.sites.choose
local notation3 (prettyPrint := false) "prog₁" => cube.signedSiteProgram paid
local notation "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)
local notation "extra₁" => setupWidth (w₁+1) (l+1)+(prefixCapacity (r₁) 32 64 (w₁) (l+1)+1+a₁)
local notation3 (prettyPrint := false) "tape₁" => tapeTemplate (R:=R₁) (r:=r₁) (link:=ℓ₁) (regs:=64) (w:=w₁)
  (e:=ec₁) (width:=w₁+1) (k:=l) (a:=extra₁) (prog₁) (geo₁).fits (pins₁)

variable (grid : LocatedSignedGridAt cube b header (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local notation "T₁" => epochs scales.τ (l+1)
local notation "copies₁" => TeamScales.width (l+1) scales.α
local notation "J₁" => (fan S)^T₁*tiles
local notation "description" => seedDescriptionWidth (l+1) (r₁) axes (d₁) (header*logWidth (r₁) (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁) (Fintype.card (Direction axes))))
local notation "cap₁" => SeedPlan.profileReserve (r₁) (l+1)
local notation "ceiling₁" => geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) (r₁) (l+1)
local notation3 (prettyPrint := false) "dir₁" => freeDirectory (R₁) (r₁)
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description

/-- The charged table uses the calendar's original query network, actual
epoch plan and signed cube. Every valid public history is assigned after
this table and its ordinary or marker addresses are fixed. -/
noncomputable def SignedCalendarAt.locatedGateTable (initial : StartupArena) :
    SeedPlan.LocatedFrozenTable cap₁ w₁ ceiling₁ (l+1) r₁ (R₁+1) tiles J₁ (fun gates o =>
      SignedTableStartupAt (aux:=φ ∘ cube.table) (q:=q) cube b (prog₁) adv c charge factor (l+1)
        gates ceiling₁ ceiling₁ o w₁ description) := by
  let plan := cal.seed.choose
  let wr := cal.seed.choose_spec.choose
  let fit := cal.seed.choose_spec.choose_spec
  have literal := (grid.template_directory (pins₁) (geo₁)).1
  have inputs := grid.packet_inputs φ q adv c charge factor coeff cal.output (tape₁) literal grid.link_eq.symm
    (order₁) position description
  exact plan.locatedFrozenTable (tape₁) (order₁) position cal.frozenWitness cube b initial l (size₁) coeff
    wr hm fit.2.1 grid.count qpos grid.log_pos grid.word_eq grid.block_pos (grid.block_le.trans_eq grid.link_eq)
    grid.sites_pos inputs cal.output.1 φ q adv c charge factor rfl cal.output.2.1

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)


local notation3 (prettyPrint := false) "layout₁" => cal.frozenLayout chart reader chargeFit
local notation3 (prettyPrint := false) "initial₁" => reader.startupArenaWith (n:=l+1) (reg:=64)
  (prog₁) (a₁) (ℓ₁) (layout₁).header
local notation3 (prettyPrint := false) "located₁" => cal.locatedGateTable grid qpos position (initial₁)
local notation3 (prettyPrint := false) "task₁" => b.frozenSignedTask cube (l+1) l (size₁) header (initial₁)
  (dir₁) cap₁ ceiling₁ (located₁).outputs (w₁) (located₁).directories

/-- The selected task starts above the actual measured packet and both
original-bundle arrays. Its descriptor and inverse permutations are exactly
the directories assigned before the selected wire table is serialized. -/
noncomputable def SignedCalendarAt.frozenTask : SignedTaskArena.Layout := task₁

/-- The genuine site literal, reference packet and public gate program on all
teams of the selected batch. The sorted bundle directories and the original
verifier literal precede every assignment of the column, pin or shared history. -/
noncomputable def SignedCalendarAt.frozenSites : SiteData (R₁) (r₁) 64 32 (w₁) (a₁) := by
  classical
  let W := cal.frozenWitness
  let named := W.routedFine position
  let sites := (Fintype.equivFin named.Site).toEmbedding
  let edges := (Fintype.equivFin named.Edge).toEmbedding
  let ports := (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
  let P := (withStartup (signedBody (cube.cubeID paid))).program
  let blank := TimedProcessor.scaleData (signedProgram (cube.cubeID paid)).program (siteLibrary SparseExterior.driver)
    (fun _ : Fin 8 => some false) (geo₁) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => false) (fun _ _ _ => false)
  exact reader.deployedFrozenSites (prog₁) P blank (geo₁).fits W position sites edges ports (copies₁)
    ((fan S)^T₁) header (layout₁) ((located₁).raw.reserve ceiling₁) (task₁) (TeamScales.exterior (ξ₁) (r₁) (l+1))

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarSourceRoom.lean
section

/-! # The complete timed source rectangle of the selected signed table and reader -/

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

local notation "n₁" => l+1
local notation "r₁" => stretch b.ρ (l+1)
local notation "size₁" => stretch b.σ (l+1)
local notation "R₁" => b.physical.teamsPred (l+1)
local notation "w₁" => b.physical.word (l+1)
local notation "ξ₁" => (scales.τ:ℝ)/5
local notation "ℓ₁" => TeamScales.link (ξ₁) (R₁+1) (l+1)
local notation "ec₁" => Wires.sortExponent (block (ξ₁) (l+1))
local notation "budget₁" => adv (adviceScale b.σ b.ρ (l+1))
local notation "pins₁" => (pairedTableParameters (l+1) (size₁)+2)*(budget₁+6)
local notation "d₁" => CoverScale.initialDepth (Cube D) (r₁) (l+1)-1
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes (d₁)
local notation3 (prettyPrint := false) "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
local notation3 (prettyPrint := false) "geo₁" => cal.sites.choose
local notation3 (prettyPrint := false) "prog₁" => cube.signedSiteProgram paid
local notation "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)
local notation "extra₁" => setupWidth (w₁+1) (l+1)+(prefixCapacity (r₁) 32 64 (w₁) (l+1)+1+a₁)
local notation3 (prettyPrint := false) "tape₁" => tapeTemplate (R:=R₁) (r:=r₁) (link:=ℓ₁) (regs:=64) (w:=w₁)
  (e:=ec₁) (width:=w₁+1) (k:=l) (a:=extra₁) (prog₁) (geo₁).fits (pins₁)

variable (grid : LocatedSignedGridAt cube b header (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local notation "T₁" => epochs scales.τ (l+1)
local notation "copies₁" => TeamScales.width (l+1) scales.α
local notation "J₁" => (fan S)^T₁*tiles
local notation "description" => seedDescriptionWidth (l+1) (r₁) axes (d₁) (header*logWidth (r₁) (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁) (Fintype.card (Direction axes))))
local notation "cap₁" => SeedPlan.profileReserve (r₁) (l+1)
local notation "ceiling₁" => geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) (r₁) (l+1)
local notation3 (prettyPrint := false) "dir₁" => freeDirectory (R₁) (r₁)
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)


local notation3 (prettyPrint := false) "layout₁" => cal.frozenLayout chart reader chargeFit
local notation3 (prettyPrint := false) "initial₁" => reader.startupArenaWith (n:=l+1) (reg:=64)
  (prog₁) (a₁) (ℓ₁) (layout₁).header
local notation3 (prettyPrint := false) "located₁" => cal.locatedGateTable grid qpos position (initial₁)
local notation3 (prettyPrint := false) "task₁" => b.frozenSignedTask cube (l+1) l (size₁) header (initial₁)
  (dir₁) cap₁ ceiling₁ (located₁).outputs (w₁) (located₁).directories

open GeometryAdviceRate TeamContraction.JointHeader Cube.Physical

/-- The actual signed witnesses, reader and raw table determine a single
fixed source rectangle. The scheduler fits both stripes, the full private
description tail and every site reconstruction on its allocated clock. -/
theorem SignedCalendarAt.frozenSourceRoom :
    let chosen := cal.locatedGateTable grid qpos position initial₁
    let t := chosen.raw.reserve ceiling₁
    let area := initial₁
    let directory := freeDirectory R₁ r₁ area.literal ℓ₁ tiles (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
    let first := freeStartWith prog₁ r₁ 32 64 w₁ (l+1)
    let fresh := area.next+7*directory.candidates
    let width := GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount cap₁ t.size chosen.outputs w₁*w₁) r₁
    let stripe := Allocation.stripe fresh cap₁ t.size chosen.outputs w₁ (area.literal/4) width
    let small := seedBoxCapacity (l+1) r₁ axes d₁ (Fintype.card (Direction axes))
    directory=dir₁ ∧ reader.packetBitCount≤r₁ ∧ 0<(layout₁).header ∧
      JointRoom directory first a₁ (signedBootStripe first) stripe ∧
      Allocation.stop fresh cap₁ t.size chosen.outputs w₁ w₁<2^w₁ ∧
      0<directory.literal/2 ∧ small≤l+1 ∧ description≤l+1 ∧ description≤directory.literal/2 ∧
      J₁*description≤(R₁+1)*r₁*(directory.literal/2) ∧
      ∀ (loc : ReaderPlacement w₁) (f : BroadcastFrame) (frame : ℕ), f.Fits w₁ frame →
        f.processors=r₁ → f.teams=R₁+1 → f.link=ℓ₁ →
        factor*(jointBudget (reader.packetAt loc).bits.length w₁+f.readTicks+2+
          ((pinSetup.slots+17*(r₁*directory.literal)+1)+GeometryAdviceRate.ticks t.size cap₁ chosen.outputs w₁ w₁))
          ≤ TeamScales.ticks ξ₁ r₁ (l+1) := by
  intro chosen t area directory first fresh width stripe small
  have installed := chosen.startup chart reader chargeFit
  obtain ⟨_,_,replica,_,room,bound,time⟩ := installed
  have literal := (grid.template_directory pins₁ geo₁).1
  have reference := (grid.template_directory pins₁ geo₁).2
  have original := reader.frozenTask_startupArena geo₁ ℓ₁ (layout₁).header
  have fields := cal.frozenLayout_fields chart reader chargeFit
  have lit : area.literal=TeamScales.literal scales.α (l+1) := congrArg StartupArena.literal original
  have same : directory=dir₁ := by dsimp only [directory]; rw [lit,literal]
  have canonical : directory=b.signedStartupDirectory (l+1) description := same.trans reference
  let makeArea (length header : ℕ) := (⟨R₁+1,r₁,TeamScales.literal scales.α (l+1),length,header,reader.packetBitCount⟩ : StartupArena)
  have equalArea := congrArg₂ makeArea grid.link_eq.symm fields.1
  have arEq := original.trans equalArea
  have nextEq : area.next = (makeArea (b.physical.link (l+1)) _).next := congrArg StartupArena.next arEq
  have paid : t.size=ceiling₁ := chosen.reserved_size
  have raw := grid.literalRanges
  have sizeBounds : 0<directory.literal/2 ∧ small≤l+1 ∧ description≤l+1 ∧ description≤directory.literal/2 ∧
      J₁*description≤(R₁+1)*r₁*(directory.literal/2) := by
    change 0<area.literal/2 ∧ small≤l+1 ∧ description≤l+1 ∧ description≤area.literal/2 ∧
      J₁*description≤(R₁+1)*r₁*(area.literal/2)
    rw [lit]
    exact raw
  refine ⟨same,replica,fields.2.1,?_,?_,sizeBounds.1,sizeBounds.2.1,sizeBounds.2.2.1,sizeBounds.2.2.2.1,sizeBounds.2.2.2.2,?_⟩
  · dsimp only [stripe,fresh,width]
    rw [paid,nextEq,canonical,lit]
    exact room
  · dsimp only [fresh]
    rw [paid,nextEq,canonical]
    exact bound
  · intro loc f frame fit rEq teams link
    rw [paid]
    change _*(jointBudget _ _+f.readTicks+2+((pinSetup.slots+17*(r₁*area.literal)+1)+_))≤_
    rw [lit]
    exact time loc f frame fit rEq teams link

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarTaskRoom.lean
section

/-! # Memory bounds on the installed signed task -/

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

local notation "n₁" => l+1
local notation "r₁" => stretch b.ρ (l+1)
local notation "size₁" => stretch b.σ (l+1)
local notation "R₁" => b.physical.teamsPred (l+1)
local notation "w₁" => b.physical.word (l+1)
local notation "ξ₁" => (scales.τ:ℝ)/5
local notation "ℓ₁" => TeamScales.link (ξ₁) (R₁+1) (l+1)
local notation "ec₁" => Wires.sortExponent (block (ξ₁) (l+1))
local notation "budget₁" => adv (adviceScale b.σ b.ρ (l+1))
local notation "pins₁" => (pairedTableParameters (l+1) (size₁)+2)*(budget₁+6)
local notation "d₁" => CoverScale.initialDepth (Cube D) (r₁) (l+1)-1
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes (d₁)
local notation3 (prettyPrint := false) "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
local notation3 (prettyPrint := false) "geo₁" => cal.sites.choose
local notation3 (prettyPrint := false) "prog₁" => cube.signedSiteProgram paid
local notation "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)
local notation "extra₁" => setupWidth (w₁+1) (l+1)+(prefixCapacity (r₁) 32 64 (w₁) (l+1)+1+a₁)
local notation3 (prettyPrint := false) "tape₁" => tapeTemplate (R:=R₁) (r:=r₁) (link:=ℓ₁) (regs:=64) (w:=w₁)
  (e:=ec₁) (width:=w₁+1) (k:=l) (a:=extra₁) (prog₁) (geo₁).fits (pins₁)

variable (grid : LocatedSignedGridAt cube b header (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local notation "T₁" => epochs scales.τ (l+1)
local notation "copies₁" => TeamScales.width (l+1) scales.α
local notation "J₁" => (fan S)^T₁*tiles
local notation "description" => seedDescriptionWidth (l+1) (r₁) axes (d₁) (header*logWidth (r₁) (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁) (Fintype.card (Direction axes))))
local notation "cap₁" => SeedPlan.profileReserve (r₁) (l+1)
local notation "ceiling₁" => geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) (r₁) (l+1)
local notation3 (prettyPrint := false) "dir₁" => freeDirectory (R₁) (r₁)
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)


local notation3 (prettyPrint := false) "layout₁" => cal.frozenLayout chart reader chargeFit
local notation3 (prettyPrint := false) "initial₁" => reader.startupArenaWith (n:=l+1) (reg:=64)
  (prog₁) (a₁) (ℓ₁) (layout₁).header
local notation3 (prettyPrint := false) "located₁" => cal.locatedGateTable grid qpos position (initial₁)
local notation3 (prettyPrint := false) "task₁" => b.frozenSignedTask cube (l+1) l (size₁) header (initial₁)
  (dir₁) cap₁ ceiling₁ (located₁).outputs (w₁) (located₁).directories

local notation "par₁" => pairedTableParameters (l+1) (size₁)
local notation "cubeEntries" => _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation "gadgets" => Fintype.card (paid.Entry ⊕ cubeEntries)
local notation "query₁" => Fintype.card (Board.Physical (par₁) (budget₁+6) w₁ (paid.Entry ⊕ cubeEntries))
local notation "guess₁" => Fintype.card (Guess (Fin (par₁)) reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))

/-- The field task and its three reader banks satisfy the actual startup
bounds on this frozen deployment, including the inverse-bank writes. -/
theorem SignedCalendarAt.frozenTask_room :
    let task := cal.frozenTask grid qpos position chart reader chargeFit
    let raw := SignedTaskArena.rawAddress (initial₁) cap₁ cube.pred
      task.cube.header.d task.cube.header.cap
    task.ScalarRoom w₁ query₁ guess₁ reader.gates (addr*(r₁*(l+1)+1)^power) ∧
    task.endAddress w₁ query₁ guess₁ reader.gates < 2^w₁ ∧
    (initial₁).next ≤ task.cube.header.header ∧ raw+(R₁+1)*(par₁+gadgets)*w₁=(initial₁).ibase ∧
    (initial₁).frame+30 < 2^w₁ ∧ (initial₁).ibase+(par₁+2)*(budget₁+6) ≤ task.tallyBits ∧
    (initial₁).hbase+(par₁+2)*(budget₁+6) ≤ task.tallyBits ∧
    (initial₁).dense+(6+3*reader.gates+query₁)*w₁ ≤ task.tallyBits := by
  let chosen := located₁
  let L := cal.frozenLayout chart reader chargeFit
  have paidBits : GeometryAdviceRate.packetWords ceiling₁ cap₁ chosen.outputs w₁ * w₁ ≤
      r₁*TeamScales.width (l+1) (95/100:ℝ) := (Nat.le_add_left _ _).trans chosen.packet_bound
  have wordPos : 1 ≤ w₁ := grid.word_eq.symm ▸ Nat.pow_pos grid.log_pos
  have ok := cal.task l rfl chart reader chargeFit description ceiling₁ chosen.outputs w₁ chosen.directories wordPos paidBits
  have arena := reader.frozenTask_startupArena (geo₁) (ℓ₁) L.header
  have headerEq := (cal.frozenLayout_fields chart reader chargeFit).1
  conv_rhs at arena => rw [headerEq,←grid.link_eq]
  have dirEq := (grid.template_directory (pins₁) (geo₁)).2
  let contract (initial : StartupArena) (directory : Directory.Layout) : Prop :=
    let task := b.frozenSignedTask cube (l+1) l (size₁) header initial directory cap₁ ceiling₁
      chosen.outputs w₁ chosen.directories
    let raw := SignedTaskArena.rawAddress initial cap₁ cube.pred task.cube.header.d task.cube.header.cap
    task.ScalarRoom w₁ query₁ guess₁ reader.gates (addr*(r₁*(l+1)+1)^power) ∧
      task.endAddress w₁ query₁ guess₁ reader.gates < 2^w₁ ∧
      initial.next ≤ task.cube.header.header ∧ raw+(R₁+1)*(par₁+gadgets)*w₁=initial.ibase ∧
      initial.frame+30 < 2^w₁ ∧ initial.ibase+(par₁+2)*(budget₁+6) ≤ task.tallyBits ∧
      initial.hbase+(par₁+2)*(budget₁+6) ≤ task.tallyBits ∧
      initial.dense+(6+3*reader.gates+query₁)*w₁ ≤ task.tallyBits
  exact (congrArg₂ contract arena dirEq).mpr ok

end Diagonal

end BorderVNP
end Computability
end OAI

end
