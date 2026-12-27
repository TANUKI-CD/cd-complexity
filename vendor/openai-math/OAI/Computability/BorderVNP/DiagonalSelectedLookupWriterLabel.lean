-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.DiagonalJointPublishedPinWriter
import OAI.Computability.BorderVNP.DiagonalCandidateReturnedScan
import OAI.Computability.BorderVNP.FragmentTaskDirectoryFields
import OAI.Computability.BorderVNP.FragmentDirectoryReturn
import OAI.Computability.BorderVNP.PackedRetainedFields
import OAI.Computability.BorderVNP.DiagonalCalendarTaskRoom
import OAI.Computability.BorderVNP.DiagonalPacketTallyBounds
import OAI.Computability.BorderVNP.DiagonalPublishedFrontWindows
import OAI.Computability.BorderVNP.DiagonalJointCalibratedClocks
import OAI.Computability.BorderVNP.DiagonalReturnedVisitTail
import OAI.Computability.BorderVNP.DiagonalBareTupleReportCut

set_option Elab.async true

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalCandidateReturnedFields.lean
section

/-! # The returned directory candidate on its installed processor fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP BurstRAM Crossing Packing RoutingISA RoutingISA.Transmission TeamContraction
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Tally LabelIndex PackedHistoryCircuit LocalRow

variable {w R dim X : ℕ} {Port I : Type*} [Fintype I] {bits : Port → ℕ}
    {ar : CubeArena.Layout} {dir : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {code : Code} {regs : Bank w} {ram : Memory w} {saved ret : Returns code pub mac regs ram}
    {pinRegs : Bank w} {pinMem : Memory w} {used frame base : ℕ}
    {host : I → Fin ar.cells} {key : I ↪ ℕ} {widths : I → ℕ} {old : Fin 81 → Word w}
    {fresh gates outputs field off ell ctl : ℕ} {profile : List Bool} {claims : List (List Bool)} {pad : ℕ}
    {word : Broadcast ar.n ar.header.d ar.header.cap} {N : Network dim Port bits}
    {cell : N.Site → Fin ar.cells} {recv : Fin (dir.directory pp lp).length → Fin ar.cells}
    {size : Fin (dir.directory pp lp).length → ℕ} {label : Fin ar.cells → Label (ar.n+1) ar.header.d}
    {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)} {owner : ℕ → Fin (R+1)}

/-- On an admitted word the selected scan gives a candidate for the actual
installed fields. Its register bank, RAM, charge and chronological evidence
all come from the supplied return. -/
theorem CandidateSite.of_returned_scan_fields
    (source : Diagonal.ReturnedWriterScan ar dir (dir.directory pp lp) pp lp fields f guess pub mac saved ret
      pinRegs pinMem used frame base host key widths old fresh gates outputs field off ell ctl profile claims pad
      word X N cell recv size label decl group owner)
    (origin : (pub 0).val=frame) (space : f.Fits w (pub 0).val) (valid : declarationInRange word)
    (allowed : broadcastAllowed R X ar.header.blocks ar.b ar.K ar.h label recv size word)
    {actualPins : Pins.Layout} (actualFields : Pins.ProcessorFields actualPins)
    (shape : pins=actualPins) (same : HEq fields actualFields)
    (traceFacts : Returns code pub mac regs ram → Prop) (evidence : traceFacts ret) :
    ∃ (r : Returns code pub mac regs ram) (site : CandidateSite (X:=X) ar dir pp lp word owner decl group
        frame base actualPins actualFields f guess pub mac pinRegs pinMem host key widths N cell recv size),
      site.OnReturn old fresh gates outputs field off ell ctl profile claims pad
        r.val.2.1 r.val.2.2 used (traceCost r.val.1) ∧ traceFacts r := by
  obtain ⟨site, observed⟩ := CandidateSite.of_returned_writer_scan source origin space valid allowed
  exact CandidateSite.reindex_fields_return (preRegs:=fun r : Returns code pub mac regs ram => r.val.2.1)
    (preMem:=fun r => r.val.2.2) (charged:=fun r => traceCost r.val.1) (physical:=traceFacts)
    actualFields shape same ⟨ret,site,observed,evidence⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenStartupOperands.lean
section

/-! # Measured operands at the chosen signed startup -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open scoped Classical BigOperators

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally rw pinWidth pc a link ec axes d : ℕ}
    (reader : ChosenReader chart (R+1) r mult tally rw pinWidth) (physical : UniversalMachine.Program)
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
    (valuation entry totals : Fin (R+1) → ℕ) (old : Fin (R+1) → Fin 81 → Word rw)
    (L : Routing.WireLayout (R+1) r link)
    {reserve o field : ℕ} (t : Table (Fin reserve ⊕ Fin 0) o field)
    (boot : Stripe) (bootBits : Fin (R+1) → List Bool) (gap : ℕ)

local_atom "tiles" => GridHosts.tileCount axes d
local_atom "boxCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local_atom "bodyCap" => BottomGridBank.bodyBudget boxCap
local_atom "H₀" => headerFactor*logWidth r (k+1)
local_atom "dB" => seedDescriptionWidth (k+1) r axes d H₀ bodyCap
local_atom "arena" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local_atom "fresh" => StartupArena.next arena+gap
local_atom "off" => StartupArena.literal arena/4
local_atom "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve t.size o field*rw) r
local_atom "st" => Allocation.stripe fresh reserve t.size o field off ell
local notation3 (prettyPrint := false) "ext" u => Allocation.fields (old u) fresh reserve t.size o field off ell
local_atom "place" => fun u : Fin (R+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (ext u)
local_atom "geometryBits" => fun _ : Fin (R+1) =>
  GeometryAdvice.serialized (GeometryAdvice.packet (w:=rw) fresh (Allocation.packed fresh reserve t.size o field rw) t
    (fun i => StartupArena.broadcastBase arena+1+Fin.val i))
local_atom "dir" => freeDirectory R r (arena).literal link tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) dB
local_atom "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord) sites edges ports
  copies bundles H₀
local_atom "data" => reader.startupSitesWith physical P S place fit dir boot st bootBits
  geometryBits strings L.header

/-- The fixed gate stripe, arena decoder and original signed descriptions
that the booted geometry semantics reads are precisely the data installed at
this site. The identification holds for all initial extended-frame words. -/
theorem ChosenReader.frozenSignedData_startup :
    reader.frozenSignedData physical P S fit W pos sites edges ports copies bundles headerFactor valuation entry totals
      old L t boot bootBits gap =
      reader.startupSitesWith physical P S place fit dir boot st bootBits geometryBits strings L.header := rfl

/-- The front timing formula reads the exact packet width, tape length and
pin count of this deployed source. In particular the packet contains a full
physical word even at a zero-width private input. -/
theorem ChosenReader.frozenSignedData_frontOperands (u : Fin (R+1)) :
    let deployed := reader.frozenSignedData physical P S fit W pos sites edges ports copies bundles headerFactor
      valuation entry totals old L t boot bootBits gap
    let G := wiringWith physical P deployed indexWidth link (k+1) ec fit
    let packet := reader.packetAt (place u)
    let slot := adviceOffsetWith physical r 32 64 rw (k+1)
    let args := (arena).unitAddresses slot packet
    let op := reader.siteOperandsWith physical P S place fit L.header u
    let f := G.transferFrame u args.header args.dst
    packet.bits.length=reader.packetBitCount ∧ rw≤packet.bits.length ∧ args.header=L.header ∧
      args.dst=(arena).broadcastBase ∧ f.literal=(arena).literal ∧
      op.layout.count=f.processors*f.literal := by
  intro deployed G packet slot args op f
  have size : rw≤packet.bits.length := by
    rw [ReferencePacket.bits_length,ReferencePacket.offset]
    exact (Nat.le_mul_of_pos_right rw (by omega)).trans (Nat.le_add_right _ _)
  exact ⟨reader.packetAt_length _,size,rfl,rfl,rfl,rfl⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalDeployedFrozenFront.lean
section

/-! # The actual deployed site as the chosen positive geometry reader -/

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


local_atom "off" => StartupArena.literal A₀/4
local_atom "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
local_atom "sitePlace" => fun u : Fin (R+1) => ReaderPlacement.inArena A₀
  (places u).valuation (places u).entry (places u).totals (Allocation.fields (pinned u) fresh reserve (Table.size t) o field off ell)
local_atom "geo" => fun _ : Fin (R+1) => GeometryAdvice.serialized (GeometryAdvice.packet (w:=rw)
  fresh (Allocation.packed fresh reserve (Table.size t) o field rw) t (fun i => (A₀).broadcastBase+1+i.val))
local_atom "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord) sites edges ports
  copies bundles (headerFactor*logWidth r (k+1))
local_atom "deployed" => reader.deployedFrozenSites physical P S fit W pos sites edges ports
  copies bundles headerFactor L t task exteriorBudget

/-- Use the installed table directly in the chosen profile geometry, including
its actual allocated reader placement, signed descriptions and exterior budget. -/
theorem ChosenReader.deployedFrozenSites_eq_startup :
    deployed = reader.startupSitesWith physical P ordinary sitePlace fit dir (signedBootStripe first)
      (Allocation.stripe fresh reserve (Table.size t) o field off ell) (fun _ => []) geo strings L.header := rfl

/-- The true deployed pin operands have exactly the sizes and broadcast pointer
in the charged startup. The returned packet and native route loop use the same
physical word width and literal count. -/
theorem ChosenReader.deployedFrozenSites_frontOperands (u : Fin (R+1)) :
    let G := wiringWith physical P deployed indexWidth link (k+1) ec fit
    let packet := reader.packetAt (sitePlace u)
    let slot := adviceOffsetWith physical r 32 64 rw (k+1)
    let args := (A₀).unitAddresses slot packet
    let op := reader.siteOperandsWith physical P ordinary sitePlace fit L.header u
    let f := G.transferFrame u args.header args.dst
    packet.bits.length=reader.packetBitCount ∧ rw≤packet.bits.length ∧ args.header=L.header ∧
      args.dst=(A₀).broadcastBase ∧ f.literal=(A₀).literal ∧ op.layout.count=f.processors*f.literal :=
  reader.frozenSignedData_frontOperands physical P ordinary fit W pos sites edges ports copies bundles headerFactor
    (fun v => (places v).valuation) (fun v => (places v).entry) (fun v => (places v).totals) (fun v => pinned v)
    L t (signedBootStripe first) (fun _ => []) gap u

open RoutingISA.Evaluator RoutingISA.CompactMachine CellMacro.Generator

/-- The witness for the particular profile returned by the actual deployed
site can be reused in its entire pin-indexed equivalence. This keeps the
subsequent placement and its public schedule at precisely that returned state. -/
theorem ChosenReader.deployedFrozenSites_profile_charge (u : Fin (R+1)) (pin : Fin indexWidth → Bool)
    (exterior : Exterior R r link → Bool) :
    let G := wiringWith physical P deployed indexWidth link (k+1) ec fit
    let packet := reader.packetAt (sitePlace u)
    let slot := adviceOffsetWith physical r 32 64 rw (k+1)
    let args := fun v => (A₀).unitAddresses slot (reader.packetAt (sitePlace v))
    let op := reader.siteOperandsWith physical P ordinary sitePlace fit L.header u
    let f := G.transferFrame u L.header (A₀).broadcastBase
    let F := G.processorFields u pin exterior (args u).ibase (args u).hbase (args u).starbase
    let init := processorMemory F rw
    let pub := (deployed).publicWords u
    let bank := (deployed).registers u
    let cost := jointBudget packet.bits.length rw+f.readTicks+2+
      ((pinSetup.slots+17*op.layout.count+1)+GeometryAdviceRate.ticks (Table.size t) reserve o field rw)
    ∀ (B : BootedPinStart SparseExterior.driver G (deployed).publicWords (deployed).registers args pin exterior u),
      let mac := install SparseExterior.driver (k+1) B.start.routines
      ∀ {dest : ℕ} {words : Fin o → ℕ} {resident : (Fin B.start.guessWidth → Bool) → Memory rw → Prop},
        ProfilePaths (withStartup pinGeometry) B.start.guessWidth pub mac bank init True cost dest words resident →
        ∀ (v : Fin B.start.guessWidth → Bool) (run : Returns (withStartup pinGeometry) pub mac bank init),
          run.val.1.flatMap TeamRAM.Event.choices=List.ofFn v →
          ∃ profile : (Fin B.start.guessWidth → Bool) ≃ Returns (withStartup pinGeometry) pub mac bank init,
            (∀ bits, (profile bits).val.1.flatMap TeamRAM.Event.choices=List.ofFn bits) ∧ profile v=run ∧
            traceCost run.val.1 ≤ jointBudget packet.bits.length rw+f.readTicks+2+
              (pinSetup.slots+17*(f.processors*f.literal)+1)+GeometryAdviceRate.ticks (Table.size t) reserve o field rw := by
  intro G packet slot args op f F init pub bank cost B mac dest words resident paths v run read
  obtain ⟨profile,actual⟩ := paths.outputs True.intro
  have given := (actual (profile.symm run)).1
  rw [Equiv.apply_symm_apply,read] at given
  have digit : profile.symm run=v := (List.ofFn_inj.mp given).symm
  have same : profile v=run := by rw [←digit,Equiv.apply_symm_apply]
  refine ⟨profile,fun g => (actual g).1,same,?_⟩
  have paid := (actual v).2.1
  rw [same] at paid
  have count : op.layout.count=f.processors*f.literal :=
    (reader.deployedFrozenSites_frontOperands physical P S fit W pos sites edges ports copies bundles headerFactor
      L t task exteriorBudget u).2.2.2.2.2
  dsimp only [cost] at paid
  rw [count] at paid
  simpa only [Nat.add_assoc] using paid


end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalDeployedJointFront.lean
section

/-! # Local front clocks of the native frozen boot dictionary -/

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
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.LabelIndex Cube.MeanChoice Crossing Packing CellAddresses
open CellAddressPhysical CellAddressCircuit RoutingISA.Evaluator LocalRow TeamContraction.JointHeader CompactMachine
open ScheduleClock CellMacro.Generator TeamContraction.ProcessorSlots.BootedPinStart

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 9500 in
/-- Charge every team of this prefix of the boot dictionary selected by running
the deployed signed site. The real row writers calibrate the common route. -/
theorem ChosenReader.deployed_joint_prefix_early :
    let tiles := GridHosts.tileCount axes d
    let capacity := seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
    let desc := seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget capacity)
    let A₀ := reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
    let dir := freeDirectory R r (StartupArena.literal A₀) link tiles
      (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) desc
    let gap := 7*(Directory.Layout.candidates dir)
    let fresh := StartupArena.next A₀+gap
    let origin := Allocation.dest fresh reserve (Table.size t) o field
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
    let ctl := controlsBase origin (ar).cables (ar).cells (dir).entries ((dir).teams*(dir).sites)
    let tabs := bases origin (ar).cables (ar).cells (dir).entries
    ∀ (profile : List Bool) (claims : List (List Bool)) (pad : ℕ) (word : Broadcast (ar).n (ar).header.d (ar).header.cap)
    {dim nSites nPorts wordDepth portWidth bitWidth : ℕ} {Port σ : Type} [Fintype Port] [Fintype σ] {bits : Port → ℕ}
    (N : Network dim Port bits) (cell : N.Site → Fin (ar).cells) (amount : N.Site → ℕ)
    (siteID : N.Site ↪ Fin nSites) (edgeID : N.Edge ↪ Fin (ar).cables) (portID : Port ↪ Fin nPorts)
    (F : Fields nSites (ar).cables nPorts (ar).cells wordDepth portWidth bitWidth σ) {z : σ → Bool}
    (original : Fin (dir).entries ↪ N.Site) (live : (Fin (dir).teams × Fin (dir).sites) ↪ Port)
    (_liveWidth : ∀ l, bits (live l)=(dir).block) (_bounds : dir.DestinationBounds)
    (fixed : Routing.Block (R+1)),
    let first := freeStartWith physical r 32 64 rw (k+1)
    let stripe := Allocation.stripe fresh reserve t.size o field off ell
    let bf := fun i : Fin (R+1) => machine.transferFrame i (args i).header (args i).dst
    let loc := fun i : Fin (R+1) => machine.pinLayout i (args i).ibase (args i).hbase (args i).starbase
    ∀ (regions : JointRoom dir first a (signedBootStripe first) stripe)
      (copiesFit : reader.packetBitCount≤r) (memFit : A₀.next<2^rw) (hw : 0<rw) (three : 2<R+1)
      (hdr : 0<L.header) (cap : L.header≤r*link) (bootClock : ∀ u, packetUnitBudget (args u).advice.count rw
        (bf u) (loc u)≤S.limit.val) (col : Fin indexWidth → Bool) (extWire : {v // PositiveExterior machine args col rw v}),
      let selected := reader.deployedFrozenSites_boots physical P S fit W pos sites edges ports
        copies bundles headerFactor L t task exteriorBudget fixed regions copiesFit memFit hw three hdr cap bootClock
      let crew := selected.2.choose col extWire
      ∀ tuple : PinStart.JointPrefix task.id (fun i => (crew i).start),
      let rr := NativeDemands.rows N cell edgeID portID dir original live task.p.privateGap
      let cpu := fun i : Fin (R+1) => machine.processorFields i col extWire.val (args i).ibase (args i).hbase (args i).starbase
      let sub := fun i : Fin (R+1) => (tuple i).1
      let pinRun := fun i : Fin (R+1) => (crew i).pins (tuple i).1
      let used := fun i : Fin (R+1) => (crew i).used+traceCost (pinRun i).val.1
      let lib := fun i : Fin (R+1) => install SparseExterior.driver (k+1) (crew i).start.routines
      let init := fun i : Fin (R+1) => processorMemory (cpu i) rw
      let Full := fun i : Fin (R+1) => Returns (withStartup pinGeometry) (pub i) (lib i) (registers i) (init i)
      let header := padded (spelling (profile++DeclarationBits.spelling word) claims) pad
      let axis := Fin.ofNat (ar.n+1) (readCode (ar.n+1) word.1)
      let geoCost := GeometryAdviceRate.ticks t.size reserve o field rw
      let cost := fun i : Fin (R+1) => jointBudget (packet₀ i).bits.length rw+(bf i).readTicks+2+
        ((pinSetup.slots+17*(op₀ i).layout.count+1)+geoCost)
      let vst := fun i : Fin (R+1) => PinStart.visits task.id (fun j => (crew j).start) (tuple i)
      ∀ (_net : Represents N cell amount siteID edgeID portID F z) (_ids : ∀ c,(F.cells c).val=c.val)
    (_wireFit : ∀ c, guessedSize N cell c+siteSize N cell c amount+suppliedSize N cell c<2^bitWidth)
    (_hk : portWidth≤bitWidth) (_hb : bitWidth≤rw) (_positive : 0<ar.cells)
    (_privateTail : dir.entries*dir.description≤dir.teams*dir.processors*(dir.literal/2))
    (_shape : profile.length=reserve) (_length : header.length=L.header)
    (_ends : ctl+28≤ar.header.header)
    (_words : Directory.ISA.wordBound (Directory.ISA.placementBound dir tabs.privatePairs tabs.livePairs ar.cellStride)<2^rw)
    (_teamCount : ar.teams=R+1) (_processors : 0<r)
    (_guard : SelectedRawWriterRoom ar dir rw exteriorBudget A₀.next reserve t.size o field)
    (_sparse : ExternalSew.intercellWidth N cell≤2*dir.teams*exteriorBudget)
    {α ξ : ℝ} (_table : RouteTableInputs ar dir α ξ (k+1) rw A₀.frame link)
    (_fixedBudget : exteriorBudget=TeamScales.exterior ξ r (k+1))
    (_lit : A₀.literal≤TeamScales.literal α (k+1)) (_headerRoom : (L.header:ℝ)≤r*((k+1:ℕ):ℝ)^(24/25:ℝ))
    (_bound : CoreAt α ξ (k+1)) (budget : PhaseCharges)
    (_window : ∀ after : ℕ → ℕ, let lab := LabelIndex.layout A₀.frame after
      lab.cells=ar.cells → lab.cableCount=ar.cables → lab.deliveryCount=rr.length → lab.labels=ar.alphabet →
      2048*(exteriorBudget+(R+1+1)^3+(rr.length+ar.header.d.choose 2)+r+1)≤budget.core ∧
        geoCost+beforeDirectory (R+1) dir.sites dir.entries+
          rawScheduleTicks ar A₀.frame A₀.broadcastBase axis.val R rr.length after≤budget.before)
    (_decoded : ∀ i : Fin (R+1), ∃ (dest : ℕ) (values : Fin o → ℕ) (ret : (Full i)),
      ProfilePaths (withStartup pinGeometry) (crew i).start.guessWidth (pub i) (lib i) (registers i)
        (init i) True (cost i) dest values
        (BootResidence (F:=(cpu i)) A₀ i slot₀ (packet₀ i) (bf i) (args i).advice (pub i) (lib i)
          header (init i) (registers i)) ∧
      ret.val.1.flatMap TeamRAM.Event.choices=List.ofFn (sub i) ∧
      PublishedPin task dir N cell edgeID portID original live A₀ i slot₀ (packet₀ i) origin task.p.privateGap (bf i)
        header (cpu i) (pub i) (lib i) (sub i) (pinRun i).val.2.1 (pinRun i).val.2.2 ret.val.2.1 ret.val.2.2
          (used i) (traceCost ret.val.1) ∧
      Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) z origin (readings ret.val.2.2) ∧
      ∀ j : Fin 37, readings ret.val.2.2 (ctl+j.val)=task.controls j.val),
    ∀ u, (crew u).used+traceCost (pinRun u).val.1+traceCost (vst u).profile.val.1+
      traceCost (vst u).routing.val.1≤budget.core+budget.before := by
  intro tiles capacity desc A₀ dir gap fresh origin routed places pinned off ell sitePlace deployed
    slot₀ packet₀ op₀ args machine pub registers ar ctl tabs profile claims pad word dim nSites nPorts wordDepth portWidth
    bitWidth Port σ _ _ bits N cell amount siteID edgeID portID F z original live liveWidth bounds fixed first stripe bf loc
    regions copiesFit memFit hw three hdr cap bootClock col extWire selected crew tuple rr cpu sub pinRun used lib init
    Full header axis geoCost cost vst net ids wireFit hk hb positive privateTail shape length ends words teamCount
    processors guard sparse α ξ table fixedBudget lit headerRoom bound budget window decoded
  classical
  let query := Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth rw (paid.Entry ⊕ ι))
  let guesses := Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
  let ordinary := SignedTaskArena.withOrdinary S (fun _ => task) A₀
    (fun _ => origin) (fun _ => 0) (fun _ => query) (fun _ => guesses) (fun _ => reader.gates)
  let extensions := fun u : Fin (R+1) => Allocation.fields (pinned u) fresh reserve t.size o field off ell
  have fitted (i : Fin (R+1)) : (op₀ i).Fits rw := by
    have h := reader.arena_fitsWith physical P ordinary fit (fun v => (places v).valuation)
      (fun v => (places v).entry) (fun v => (places v).totals) extensions L i hdr copiesFit memFit
    have op := reader.siteOperands_arenaWith physical P ordinary fit (fun v => (places v).valuation)
      (fun v => (places v).entry) (fun v => (places v).totals) extensions L i
    exact (congrArg (fun b : PacketOperands => b.Fits rw) op).mp h.1
  have block : 0<dir.block := by
    change 0<blockWidth (r*(k+1)) tiles
    have vp : 0<tiles := Fintype.card_pos
    apply Nat.pos_of_ne_zero
    intro zero
    have volume := (ceilDiv_le_iff_le_mul vp).mp zero.le
    have volumePos := Nat.mul_pos processors (Nat.succ_pos k)
    simp at volume
    omega
  let raw := SignedTaskArena.rawAddress A₀ ar.header.profile ar.n ar.header.d ar.header.cap
  let rcv := NativeDemands.receiver N cell edgeID portID dir original live task.p.privateGap bounds
  choose dest values ret paths digits pubRun image controls using decoded
  have choice := fun u => reader.deployedFrozenSites_profile_charge physical P S fit W pos sites edges ports copies
    bundles headerFactor L t task exteriorBudget u col extWire.val (crew u) (paths u) (sub u) (ret u) (digits u)
  choose dictionary spells dictAt costFit using choice
  have received := fun u => reader.deployedFrozenSites_pin_writer physical P S fit W pos sites edges ports copies bundles
    headerFactor L t task exteriorBudget profile claims pad word N cell amount siteID edgeID portID F original live liveWidth
    bounds task.id crew tuple u net ids wireFit hk hb positive privateTail (pf:=cpu u) (ad:=(args u).advice) (dictionary u) (spells u) (ret u) (digits u)
    ((paths u).memory (ret u) (sub u) (digits u)) (pubRun u) (image u) (controls u)
    shape length (fitted u) ends words teamCount processors guard sparse table
  choose epoch published mid scan atEpoch atPub empty paid scanAt scanCost sources inputSize pointers slotted rawInput
    rowPlacement writer dims using fun u => (received u).2.2.2
  let writer₀ := (slotted 0).some
  have budgetFits : exteriorBudget<2^rw := by
    calc exteriorBudget ≤ 1000000*exteriorBudget := Nat.le_mul_of_pos_left _ (by decide)
         _ ≤ 1000000*exteriorBudget*(R+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos R)
         _ < 2^rw := guard.scaled
  have originFit (i : Fin (R+1)) : (pub i 0).val=A₀.frame := by
    have pubAt := (reader.deployedFrozenSites_publication physical P S fit W pos sites edges ports copies bundles
      headerFactor L t task exteriorBudget i budgetFits).1
    exact (congrArg Fin.val (congrFun pubAt 0)).trans ((op₀ i).frameBase_word _ (fitted i))
  have pinRoom (u : Fin (R+1)) : A₀.frame+13<(args u).ibase ∧ (args u).ibase+(loc u).count≤ar.header.header := by
    change A₀.frame+13<A₀.ibase ∧ A₀.hbase≤ar.header.header
    refine ⟨?_,(Nat.le_add_right _ A₀.count).trans ((Nat.le_add_right A₀.next _).trans writer₀.rawEnd)⟩
    unfold StartupArena.ibase StartupArena.broadcastBase StartupArena.dense
    omega
  have fitsClock (u : Fin (R+1)) := window (readings (scan u).val.2.2) (dims u).1 (dims u).2.1
    (dims u).2.2.1 (dims u).2.2.2
  let rowPriv := NativeDemands.privatePair N cell edgeID portID dir original live task.p.privateGap
  let rowLive := NativeDemands.livePair N cell edgeID portID dir original live task.p.privateGap
  let sizes := fun i : Fin rr.length => (rr[i.val]'i.isLt).width
  let label := meanPackedLabel N cell rcv sizes (List.finRange ar.cells) ar.n ar.header.d (Nat.zero_lt_of_lt guard.two)
  let previous := routingExtension (task.extension raw 0 rw (signedBudgetWords rw exteriorBudget)) dir origin ar.cables ar.cells
  have localClock : ∀ u, ProfileClock (ar:=ar) task.id crew tuple u L.header reader.packetBitCount geoCost
      (deliveryScanTicks dir.entries (R+1) dir.sites) (scan u).val.2 budget := joint_calibrated_clocks (ar:=ar) (G:=machine) (pub:=pub) (reg:=registers) (args:=args)
    (D:=dir) (pp:=rowPriv) (lp:=rowLive) (frame:=A₀.frame) (hdr:=L.header) (α:=α) (ξ:=ξ)
    (atWriter:=fun i => (scan i).val.2) task.id crew tuple word label rcv epoch published empty scanAt (fun i => (writer i).some)
    table originFit (fun _ => rfl) (fun i => pointers i _) sources inputSize pinRoom (fun i => (selected.1 i).1.physical)
    writer₀ (atPub 0) rfl rfl rfl lit headerRoom previous fresh t.size o field off ell ctl profile claims pad (fixedBudget ▸ rawInput 0)
    (received 0).2.1 (fixedBudget ▸ (received 0).2.2.1) (NativeDemands.receiver_val N cell edgeID portID dir original live task.p.privateGap bounds) processors (Nat.le_refl 2) block budget reader.packetBitCount
    geoCost bound (fixedBudget ▸ (fitsClock 0).1) (fun i => (fitsClock i).2)
  intro u
  have count := reader.packetAt_length (sitePlace u)
  have operands := reader.deployedFrozenSites_frontOperands physical P S fit W pos sites edges ports copies bundles headerFactor
    L t task exteriorBudget u
  apply localClock u (dictionary u) (scan u) operands.2.2.1 (operands.2.1.trans_eq count) copiesFit (spells u)
  · change traceCost ((dictionary u) (sub u)).val.1 ≤ jointBudget reader.packetBitCount rw+(bf u).readTicks+2+
        (pinSetup.slots+17*((bf u).processors*(bf u).literal)+1)+geoCost
    rw [dictAt u,←count]
    exact costFit u
  · rfl
  · exact scanCost u

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCandidateLookupPublication.lean
section

/-! # Signed lookup publication from the admitted physical site histories -/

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

/-- The signed publication carried by this selected family of candidate sites.
Its two native returns and its full writer history use these sites directly. -/
noncomputable abbrev PreparationFrame.WriterProjection.candidatePublication
    (site : ∀ (x : X) u, CandidateSite («X»:=volume) ar D pp lp word owner decl grp frame receivingBase
    (PL u) (G.processorFields u pin x.val (ib u) (hb u) (sb u)) (BF u) (guess u) (pub x u) (mac x u)
    (reg x u) (mem x u) host key sizes N cell recv amount)
    (F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back))
    (proj : PreparationFrame.WriterProjection G wire ar D pp lp owner decl grp frame header pin guess dst ib hb sb
      (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back) (fun x u => (site (back x) u).epoch)
      (fun x u => (site (back x) u).published) (fun x u => (site (back x) u).receipt.endReg) (fun x u => (site (back x) u).receipt.out)
      (fun x u => (site (back x) u).receipt.events) (fun x u => (site (back x) u).receipt.history) F) : F.LookupPublication task :=
  ⟨D,pp,lp,owner,grp,frame,guess,dst,ib,hb,sb,
    fun x u => (site (back x) u).epoch,fun x u => (site (back x) u).published,
    fun x u => (site (back x) u).receipt.endReg,fun x u => (site (back x) u).receipt.out,
    fun x u => (site (back x) u).receipt.events,fun x u => (site (back x) u).receipt.history,proj⟩

/-- The same signed writer which supplies the epoch and directory returns
also supplies the actual scanner, fixed constants and decoded pointer words
on every admitted exterior and reached team. -/
theorem PreparationFrame.WriterProjection.candidateSharedCubeWords
    (site : ∀ (x : X) u, CandidateSite («X»:=volume) ar D pp lp word owner decl grp frame receivingBase
    (PL u) (G.processorFields u pin x.val (ib u) (hb u) (sb u)) (BF u) (guess u) (pub x u) (mac x u)
    (reg x u) (mem x u) host key sizes N cell recv amount)
    (F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back))
    (proj : PreparationFrame.WriterProjection G wire ar D pp lp owner decl grp frame header pin guess dst ib hb sb
      (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back) (fun x u => (site (back x) u).epoch)
      (fun x u => (site (back x) u).published) (fun x u => (site (back x) u).receipt.endReg) (fun x u => (site (back x) u).receipt.out)
      (fun x u => (site (back x) u).receipt.events) (fun x u => (site (back x) u).receipt.history) F)
    (signed : ∀ (x : X) u, ∃ (old : Fin 81 → Word w) (origin edges cells pinned subtotal : ℕ),
      (site x u).old=routingExtension (task.extension pinned u.val subtotal old) D origin edges cells)
    (valid : declarationInRange word)
    (axes : task.cube.header.a=task.cube.n+1) (space : task.after.packed≤2^w) :
    ∀ (x : HeaderExterior wire header) (u : Fin (R+1)), SharedCubeWords task decl F.group u.val
      (readings ((pub ∘ back) x u)) (F.source x u) count := by
  intro x u
  let z := site (back x) u
  obtain ⟨old,origin,edges,cells,pinned,subtotal,installed⟩ := signed (back x) u
  have boot := z.input
  rw [show z.old=routingExtension (task.extension pinned (BF u).team subtotal old) D origin edges cells from installed] at boot
  rw [proj.groupNumber]
  exact z.receipt.shared_cube_words task z.placement (BF u) old origin edges cells pinned subtotal z.fresh z.gates
    z.outputs z.width z.off z.ell z.control z.profile z.claims z.pad word z.actual boot valid axes space (proj.image x u)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedLookupSites.lean
section

/-! # Keeping each attained signed site when forming an admissible lookup frame -/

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
/-- The calibrated publication and its actual per-site observations,
retained together when selecting an admissible frame. -/
structure PreparationFrame.SelectedLookupSites
    (F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back))
    (evidence : ∀ (x : HeaderExterior skeleton header) (u : Fin (R+1)), atSite(x,u) → Prop) where
  /-- One physically returned signed processor at each exterior and team. -/
  site : ∀ (x : HeaderExterior skeleton header) (u : Fin (R+1)), atSite(x,u)
  attained : ∀ x u, evidence x u (site x u)
  projection : PreparationFrame.WriterProjection G wire ar D pp lp owner decl grp frame header pin guess dst ib hb sb
      (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back) (fun x u => (site (back x) u).epoch)
      (fun x u => (site (back x) u).published) (fun x u => (site (back x) u).receipt.endReg) (fun x u => (site (back x) u).receipt.out)
      (fun x u => (site (back x) u).receipt.events) (fun x u => (site (back x) u).receipt.history) F

variable {G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
  pub mac reg mem host key sizes N cell label recv amount wire same}

/-- Read the publication of the selected family at its true epoch, directory
return, and complete shared-writer run. -/
noncomputable abbrev PreparationFrame.SelectedLookupSites.publication
    {F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back)}
    {evidence : ∀ (x : HeaderExterior skeleton header) (u : Fin (R+1)), atSite(x,u) → Prop}
    (chosen : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
      pub mac reg mem host key sizes N cell label recv amount wire same evidence) : F.LookupPublication task :=
  chosen.projection.candidatePublication G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase
    owner word pub mac reg mem host key sizes N cell label recv amount wire same chosen.site F

/-- The original signed candidate whose returns run at this exterior on the
chosen wire. The input remains the one before the layout was widened. -/
noncomputable abbrev PreparationFrame.SelectedLookupSites.returnedSite
    {F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back)}
    {evidence : ∀ (x : HeaderExterior skeleton header) (u : Fin (R+1)), atSite(x,u) → Prop}
    (chosen : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
      pub mac reg mem host key sizes N cell label recv amount wire same evidence) (x : HeaderExterior wire header) (u : Fin (R+1)) :=
  chosen.site (back x) u

/-- In the chosen frame, the original per-pin evidence and all shared-writer
stages refer to exactly the same return, including the memory from which
the frame reads its source words. -/
theorem PreparationFrame.SelectedLookupSites.returnedSiteStages
    {F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back)}
    {evidence : ∀ (x : HeaderExterior skeleton header) (u : Fin (R+1)), atSite(x,u) → Prop}
    (chosen : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
      pub mac reg mem host key sizes N cell label recv amount wire same evidence) (x : HeaderExterior wire header) (u : Fin (R+1)) :
    evidence (back x) u (chosen.returnedSite x u) ∧
    chosen.publication.epoch x u=(chosen.returnedSite x u).epoch ∧
    chosen.publication.published x u=(chosen.returnedSite x u).published ∧
    chosen.publication.history x u=(chosen.returnedSite x u).receipt.history ∧
    F.source x u=readings (chosen.returnedSite x u).receipt.history.sharedInput :=
  ⟨chosen.attained _ _,rfl,rfl,rfl,chosen.projection.image x u⟩

/-- The common frame address remains the physical address used by every
returned site, also after the relayout of the exterior wires. -/
theorem PreparationFrame.SelectedLookupSites.commonFrame
    {F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back)}
    {evidence : ∀ (x : HeaderExterior skeleton header) (u : Fin (R+1)), atSite(x,u) → Prop}
    (chosen : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
      pub mac reg mem host key sizes N cell label recv amount wire same evidence) (x : HeaderExterior wire header) (u : Fin (R+1)) :
    readings ((pub ∘ back) x u) 0=chosen.publication.frame :=
  (chosen.site (back x) u).origin

/-- Read a signed source packet on this family's actual published state.
The raw words, directory and header all come from the retained candidate. -/
theorem PreparationFrame.SelectedLookupSites.sharedCubeWords
    {F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back)}
    {evidence : ∀ (x : HeaderExterior skeleton header) (u : Fin (R+1)), atSite(x,u) → Prop}
    (chosen : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
      pub mac reg mem host key sizes N cell label recv amount wire same evidence)
    (signed : ∀ (x : X) u, ∃ (old : Fin 81 → Word w) (origin edges cells pinned subtotal : ℕ),
      (chosen.site x u).old=routingExtension (task.extension pinned u.val subtotal old) D origin edges cells)
    (valid : declarationInRange word) (axes : task.cube.header.a=task.cube.n+1) (space : task.after.packed≤2^w)
    (x : HeaderExterior wire header) (u : Fin (R+1)) :
    SharedCubeWords task decl F.group u.val (readings ((pub ∘ back) x u)) (F.source x u)
      (chosen.publication.directory.directory chosen.publication.privatePlacement chosen.publication.livePlacement).length :=
  chosen.projection.candidateSharedCubeWords G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase
    owner word pub mac reg mem host key sizes N cell label recv amount wire same chosen.site F signed valid axes space x u

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedLookupFrame.lean
section

/-! # The admitted frame and lookup publication selected by the signed sites -/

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


variable {α ξ : ℝ} {scale : ℕ}
local notation3 (prettyPrint := false) "siteAt(" x "," u ")" =>
  CandidateSite («X»:=TeamScales.exterior ξ r scale) ar D pp lp word owner decl grp frame receivingBase
    (PL u) (G.processorFields u pin (Subtype.val x) (ib u) (hb u) (sb u)) (BF u) (guess u) (pub x u) (mac x u)
    (reg x u) (mem x u) host key sizes N cell recv amount

set_option maxRecDepth 7500 in
set_option maxHeartbeats 2600000 in
/-- The physically returned epoch and signed writer already give a lookup
publication before choosing any report continuation or an owned-row builder. -/
theorem signedSelectedLookupSites (len : header.length=skeleton.header)
    (fit : Diagonal.RouteTableInputs ar D α ξ scale w frame link)
    (P₀ : (x : X) → (u : Fin (R+1)) → siteAt(x,u) → Prop) (perPin : ∀ x u, ∃ z, P₀ x u z)
    (subRoom : ∀ u, frame+13 < ib u ∧ ib u+(PL u).count≤task.cube.header.header)
    (copied : ∀ x : X, ReturnedHeaders G pin x.val skeleton w)
    (processors : D.processors=r) (literal : D.literal=G.program.length+t) (teams : D.teams=R+1)
    (literalRoom : D.literal≤TeamScales.literal α scale) (headRoom : (skeleton.header:ℝ)≤r*(scale:ℝ)^(24/25:ℝ))
    (valid : declarationInRange word) :
    ∃ (wire₀ : WireLayout (R+1) r link) (h : wire₀.header=skeleton.header),
      let previous := (HeaderExterior.changeLayout skeleton wire₀ h header).symm
      ∃ F : PreparationFrame G wire₀ ar decl header pin (pub ∘ previous) (mac ∘ previous) (reg ∘ previous) (mem ∘ previous),
        Nonempty (F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner
          word pub mac reg mem host key sizes N cell label recv amount wire₀ h P₀) := by
  obtain ⟨z,paid,wire₀,h,F,proj⟩ := signed_selected_candidates G skeleton header len ar D pp lp pin guess dst ib hb sb
    frame receivingBase owner grp word pub mac reg mem fit host key sizes N cell recv amount P₀ perPin subRoom copied
    processors literal teams literalRoom headRoom valid
  exact ⟨wire₀,h,F,⟨⟨z,paid,proj⟩⟩⟩

set_option maxRecDepth 7500 in
set_option maxHeartbeats 2600000 in
/-- Select the admitted frame and its original site witnesses together.
The resulting lookup publication keeps the charged epoch and writer of
each selected positive pin on the chosen reference layout. -/
theorem signedAdmittedCandidate_lookupSites (len : header.length=skeleton.header)
    (fit : Diagonal.RouteTableInputs ar D α ξ scale w frame link)
    (P₀ : (x : X) → (u : Fin (R+1)) → siteAt(x,u) → Prop) (perPin : ∀ x u, ∃ z, P₀ x u z)
    (subRoom : ∀ u, frame+13 < ib u ∧ ib u+(PL u).count≤task.cube.header.header)
    (copied : ∀ x : X, ReturnedHeaders G pin x.val skeleton w)
    (processors : D.processors=r) (literal : D.literal=G.program.length+t) (teams : D.teams=R+1)
    (literalRoom : D.literal≤TeamScales.literal α scale) (headRoom : (skeleton.header:ℝ)≤r*(scale:ℝ)^(24/25:ℝ))
    (fixed : Block (R+1)) (template : Frame) (S : SourceReports ar own)
    (signed : ∀ (x : X) (u : Fin (R+1)) (z : siteAt(x,u)), P₀ x u z →
      ∃ (old : Fin 81 → Word w) (origin edges cells pinned subtotal : ℕ),
        z.old=routingExtension (task.extension pinned u.val subtotal old) D origin edges cells)
    (valid : declarationInRange word)
    (allowed : broadcastAllowed R (TeamScales.exterior ξ r scale) task.cube.header.blocks task.cube.b task.cube.K task.cube.h
      label recv amount word)
    (axes : task.cube.header.a=task.cube.n+1) (space : task.after.packed≤2^w)
    (values : CubeConstants.valueBound task.id<2^w) (room : task.cube.ReplayRoom w frame) (copies : 1≤task.cube.K)
    (after : ∀ z : (x : X) → (u : Fin (R+1)) → siteAt(x,u), (∀ x u, P₀ x u (z x u)) →
      ∀ (wire₀ : WireLayout (R+1) r link) (h : wire₀.header=skeleton.header),
      let previous := (HeaderExterior.changeLayout skeleton wire₀ h header).symm
      ∀ F : PreparationFrame G wire₀ ar decl header pin (pub ∘ previous) (mac ∘ previous) (reg ∘ previous) (mem ∘ previous),
        PreparationFrame.WriterProjection G wire₀ ar D pp lp owner decl grp frame header pin guess dst ib hb sb
          (pub ∘ previous) (mac ∘ previous) (reg ∘ previous) (mem ∘ previous) (fun x u => (z (previous x) u).epoch)
          (fun x u => (z (previous x) u).published) (fun x u => (z (previous x) u).receipt.endReg)
          (fun x u => (z (previous x) u).receipt.out) (fun x u => (z (previous x) u).receipt.events)
          (fun x u => (z (previous x) u).receipt.history) F → F.AfterOwned task fixed label recv amount template count S) :
    ∃ (wire₀ : WireLayout (R+1) r link) (h : wire₀.header=skeleton.header),
      let previous := (HeaderExterior.changeLayout skeleton wire₀ h header).symm
      ∃ (F : PreparationFrame G wire₀ ar decl header pin (pub ∘ previous) (mac ∘ previous) (reg ∘ previous) (mem ∘ previous))
        (B : F.Builders fixed task.id own), F.SourceAgreement fixed S B ∧ F.ObservedBuilders fixed task.id own template total B ∧
          Nonempty (F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner
            word pub mac reg mem host key sizes N cell label recv amount wire₀ h P₀) := by
  obtain ⟨wire₀,h,F,B,agree,observed,site,kept,proj⟩ := signedAdmittedCandidate G skeleton header task D pp lp
    pin guess dst ib hb sb frame receivingBase owner word pub mac reg mem host key sizes N cell label recv amount
    len fit P₀ perPin subRoom copied processors literal teams literalRoom headRoom fixed template S signed valid
    allowed axes space values room copies after
  exact ⟨wire₀,h,F,B,agree,observed,⟨⟨site,kept,proj⟩⟩⟩

set_option maxRecDepth 7500 in
set_option maxHeartbeats 2600000 in
/-- Keep the returned-ownership readback for the very sites that produced
the signed builder. The continuation and the retained observation are
evaluated on one selection before that builder is formed. -/
theorem signedAdmittedCandidate_withReadback (len : header.length=skeleton.header)
    (fit : Diagonal.RouteTableInputs ar D α ξ scale w frame link)
    (P₀ : (x : X) → (u : Fin (R+1)) → siteAt(x,u) → Prop) (perPin : ∀ x u, ∃ z, P₀ x u z)
    (subRoom : ∀ u, frame+13 < ib u ∧ ib u+(PL u).count≤task.cube.header.header)
    (copied : ∀ x : X, ReturnedHeaders G pin x.val skeleton w)
    (processors : D.processors=r) (literal : D.literal=G.program.length+t) (teams : D.teams=R+1)
    (literalRoom : D.literal≤TeamScales.literal α scale) (headRoom : (skeleton.header:ℝ)≤r*(scale:ℝ)^(24/25:ℝ))
    (fixed : Block (R+1)) (template : Frame) (S : SourceReports ar own)
    (signed : ∀ (x : X) (u : Fin (R+1)) (z : siteAt(x,u)), P₀ x u z →
      ∃ (old : Fin 81 → Word w) (origin edges cells pinned subtotal : ℕ),
        z.old=routingExtension (task.extension pinned u.val subtotal old) D origin edges cells)
    (valid : declarationInRange word)
    (allowed : broadcastAllowed R (TeamScales.exterior ξ r scale) task.cube.header.blocks task.cube.b task.cube.K task.cube.h
      label recv amount word)
    (axes : task.cube.header.a=task.cube.n+1) (space : task.after.packed≤2^w)
    (values : CubeConstants.valueBound task.id<2^w) (room : task.cube.ReplayRoom w frame) (copies : 1≤task.cube.K)
    (K : ∀ (wire₀ : WireLayout (R+1) r link) (h : wire₀.header=skeleton.header),
      let previous :=  (HeaderExterior.changeLayout skeleton wire₀ h header).symm
      ∀ F : PreparationFrame G wire₀ ar decl header pin (pub ∘ previous) (mac ∘ previous) (reg ∘ previous) (mem ∘ previous),
        F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
          pub mac reg mem host key sizes N cell label recv amount wire₀ h P₀ → Prop)
    (retained : ∀ (wire₀ : WireLayout (R+1) r link) (h : wire₀.header=skeleton.header),
      let previous :=  (HeaderExterior.changeLayout skeleton wire₀ h header).symm
      ∀ (F : PreparationFrame G wire₀ ar decl header pin (pub ∘ previous) (mac ∘ previous) (reg ∘ previous) (mem ∘ previous))
        (z : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
          pub mac reg mem host key sizes N cell label recv amount wire₀ h P₀),
        F.AfterOwned task fixed label recv amount template count S ∧ K wire₀ h F z) :
    ∃ (wire₀ : WireLayout (R+1) r link) (h : wire₀.header=skeleton.header),
      let previous := (HeaderExterior.changeLayout skeleton wire₀ h header).symm
      ∃ (F : PreparationFrame G wire₀ ar decl header pin (pub ∘ previous) (mac ∘ previous) (reg ∘ previous) (mem ∘ previous))
        (B : F.Builders fixed task.id own), F.SourceAgreement fixed S B ∧ F.ObservedBuilders fixed task.id own template total B ∧
          ∃ z : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner
            word pub mac reg mem host key sizes N cell label recv amount wire₀ h P₀, K wire₀ h F z := by
  obtain ⟨wire₀,h,F,⟨z⟩⟩ := signedSelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb
    frame receivingBase owner word pub mac reg mem host key sizes N cell label recv amount len fit P₀ perPin subRoom
    copied processors literal teams literalRoom headRoom valid
  obtain ⟨next,observed⟩ := retained wire₀ h F z
  obtain ⟨B,agree,seen⟩ := signedCandidateFrameBuilders G skeleton header task D pp lp pin guess dst ib hb sb frame
    receivingBase owner word pub mac reg mem host key sizes N cell label recv amount wire₀ h z.site F z.projection
    fixed template S (fun x u => signed x u (z.site x u) (z.attained x u)) valid allowed axes space values room copies next
  exact ⟨wire₀,h,F,B,agree,seen,z,observed⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedCandidateWriterLookup.lean
section

/-! # Reading the lookup selected by a candidate writer -/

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
local_atom "X" => HeaderExterior skeleton header
local notation3 (prettyPrint := false) "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation3 (prettyPrint := false) "BF" u => G.transferFrame u skeleton.header (dst u)


set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

local notation3 (prettyPrint := false) "atSite(" x "," u ")" => CandidateSite («X»:=volume) ar D pp lp word owner decl grp frame receivingBase
    (PL u) (G.processorFields u pin (Subtype.val x) (ib u) (hb u) (sb u)) (BF u) (guess u) (pub x u) (mac x u)
    (reg x u) (mem x u) host key sizes N cell recv amount

variable {G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
  pub mac reg mem host key sizes N cell label recv amount}

/-- Keep the site, its evidence and its calibrated writer from the same
candidate selection, on the wire chosen by that selection. -/
noncomputable def selectedLookupOfCandidateWriters
    (evidence : (x : X) → (u : Fin (R+1)) → atSite(x,u) → Prop)
    (result : ∃ site : (x : X) → (u : Fin (R+1)) → atSite(x,u),
      (∀ x u, evidence x u (site x u)) ∧
        ∃ (wire : WireLayout (R+1) r link) (same : wire.header = skeleton.header),
          let back := (HeaderExterior.changeLayout skeleton wire same header).symm
          ∃ F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back),
            PreparationFrame.WriterProjection G wire ar D pp lp owner decl grp frame header pin guess dst ib hb sb
              (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back) (fun x u => (site (back x) u).epoch)
              (fun x u => (site (back x) u).published) (fun x u => (site (back x) u).receipt.endReg)
              (fun x u => (site (back x) u).receipt.out) (fun x u => (site (back x) u).receipt.events)
              (fun x u => (site (back x) u).receipt.history) F) :=
  let site := result.choose
  let attained := result.choose_spec
  let allocated := attained.2
  let wire := allocated.choose
  let same := allocated.choose_spec.choose
  let writer := allocated.choose_spec.choose_spec
  let F := writer.choose
  PreparationFrame.SelectedLookupSites.mk (task:=task) (skeleton:=skeleton) (header:=header)
    (wire:=wire) (same:=same) (F:=F) (evidence:=evidence) (word:=word) (label:=label) site attained.1 writer.choose_spec

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedLookupWriterLabel.lean
section

/-! # The label used by the returned sites on the selected writer frame -/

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

/-- The label used to compute the declared team of every retained site. -/
noncomputable abbrev PreparationFrame.SelectedLookupSites.writerLabel
    {F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back)}
    {evidence : ∀ (x : X) (u : Fin (R+1)), atSite(x,u) → Prop}
    (chosen : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
      pub mac reg mem host key sizes N cell label recv amount wire same evidence)
    := (fun _ : type_of% chosen => label) chosen

end TeamContraction

end BorderVNP
end Computability
end OAI

end
