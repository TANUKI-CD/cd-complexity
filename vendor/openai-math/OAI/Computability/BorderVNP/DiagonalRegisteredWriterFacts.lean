-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.DiagonalCandidateReturnedScan
import OAI.Computability.BorderVNP.DiagonalJointCalibratedClocks
import OAI.Computability.BorderVNP.DiagonalRoutedReportCutSupport
import OAI.Computability.BorderVNP.DiagonalSourcePhysicalReportCursor
import OAI.Computability.BorderVNP.DiagonalSupportedReaderClock
import OAI.Computability.BorderVNP.DiagonalSignedIssuedReportBodies
import OAI.Computability.BorderVNP.DiagonalReportEmissionOwners
import OAI.Computability.BorderVNP.RoutingISASignedReaderSources
import OAI.Computability.BorderVNP.DiagonalEmittedReportFrame
import OAI.Computability.BorderVNP.DiagonalReferenceDeclaredGroup
import OAI.Computability.BorderVNP.DiagonalAdmittedSourceCuts
import OAI.Computability.BorderVNP.DiagonalSelectedLookupWriterLabel
import OAI.Computability.BorderVNP.DiagonalCalendarPlannerSourceSlots
import OAI.Computability.BorderVNP.DiagonalCalendarReturnedOwner

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalIssuedWriterOperand.lean
section

/-! # The physical writer at the public operand of an original team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit



open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank LocalRow BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

open CellMacro.Generator RoutingISA.CompactMachine PackedHistoryCircuit

variable {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits)
    (cell : N.Site → Fin task.cube.cells) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (origin gap : ℕ)
    (f : BroadcastFrame) (hdr : List Bool) (fields : Pins.ProcessorFields (a.operands u slot packet).layout)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (v : Fin g → Bool)
    (postPin : Bank w) (pinMem : Memory w) (preRegs : Bank w) (prePlace : Memory w) (usedPin profCost : ℕ)

/-- Read the two placement arrays and their writer from the native epoch and
publication registered by this pin. The resulting locations and writer are
indexed by the public operand of the received team. -/
theorem PublishedPin.writer_at_frame_of_returns
    (sources : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields
      pub mac v postPin pinMem preRegs prePlace usedPin profCost)
    (epoch : Returns epochPlacement pub mac postPin pinMem)
    (published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2)
    (operand : Arg → Word w) (mid : Memory w) (public_eq : operand=pub)
    (head : (operand 0).val=a.frame) (middle_eq : epoch.val.2.2=mid) :
    let loc := privateLayout (operand 0).val origin task.cube.cables task.cube.cells dir.entries dir.description gap
    let tabs := bases origin task.cube.cables task.cube.cells dir.entries
    let pp := Directory.ISA.placement (readings mid) (loc).raw
    let lp := Directory.ISA.placement (readings mid) (tabs).livePairs
    published.val.2.2=Directory.ISA.publish mid (operand 0).val a.next (dir.directory pp lp) ∧
    (loc).Fits w (readings prePlace) ∧ (loc).Image (readings prePlace) dir.entries (readings mid) ∧
    Nonempty (SlottedWriter task.cube dir pp lp (a.operands u slot packet).layout operand mid a.next
      (Sum.elim (Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells))
        (cell ∘ original))
      (numbered (reserveID (C:=task.cube.cells) (suppliedID N cell edgeID portID)))
      (Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)) (fun _ => dir.description))) := by
  subst operand
  simpa only [head, middle_eq] using
    (PublishedPin.actual_slotted task dir N cell edgeID portID original live a u slot packet origin gap f hdr
      fields pub mac v postPin pinMem preRegs prePlace usedPin profCost sources epoch published)

end PackedHistoryCircuit

namespace FiniteEvaluator.CubeAllocation

open RoutingISA Packing VPVNP.BurstRAM

/-- The issued owner retains the writer's published RAM at its physical
address after identifying the native publication with the emitted memory. -/
theorem HostRetention.at_written_memory {w head : ℕ} {ar : CubeArena.Layout}
    {published written : Memory w} {before after : ℕ → ℕ} (same : published=written)
    (kept : HostRetention ar head (readings published) before after) :
    HostRetention ar head (readings written) before after :=
  same ▸ kept

end FiniteEvaluator.CubeAllocation

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenReportPreparation.lean
section

/-! # The submitted report and original allocation on a frozen control return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Cover Packing Packing.DeckGrid PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open Diagonal.ExternalSew Diagonal.CellEntries BorderVNP.Epoch
open TeamScales TeamContraction ParseBatch ParseBatchVerifier Prewire RoutingISA RoutingISA.SignedTaskArena
open DiagonalTallyAllocation DiagonalTallyCellReports VPVNP
open scoped Classical BigOperators BorderVNP.Epoch.Cube

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {sc : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} sc (E+1) dlog Q A B j)
    {k size R r t pins link inner depth J leaves copies : ℕ}
    {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner (k+1) Edge}
    {order : Fin (GridHosts.tileCount (Fintype.card (Epoch.Cube D)) depth) ≃ (Fin (Fintype.card (Epoch.Cube D)) → Deck (depth+2))}
    {state : ParseTable.State (Fin (k+1) × Bool) size}
    (W : WiredWitness G (Fin.last k) D (Fintype.card (Epoch.Cube D)) depth order state)
variable (position : (Fin (Fintype.card (Epoch.Cube D)) → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖≤1})
    (origin : Fin J ≃ Fin leaves × (Fin (Fintype.card (Epoch.Cube D)) → Deck (depth+2)))
    (code : PairedParameters k size ↪ ℕ) {ns ne np qe qa : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (channels : ((Fin (Fintype.card (Epoch.Cube D)) → Deck (depth+2)) × Direction (Fintype.card (Epoch.Cube D))) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount (Fintype.card (Epoch.Cube D)) depth) ↪ Fin qa)
    (slot base : Fin J → ℕ) (bank : Fin J → ℕ → Bool)
    (initial : TeamContraction.ProcessorSlots.StartupArena) (dir : Directory.Layout)
    (headerFactor profile ceiling outputs field : ℕ) (dirs : GeometryDirectories)
local_atom "source" => fun j : Fin J =>
  W.seedUseBundle position code sites edges ports channels groups (origin j).2 (slot j) (base j) copies (bank j)
local_atom "task" =>
  b.frozenSignedTask cube (k+1) k size headerFactor initial dir profile ceiling outputs field dirs

open FiniteEvaluator ReportDirectory
variable {frame ctl team offsets live nports bitWidth : ℕ}
local_atom "w" => b.physical.word (k+1)
local_atom "digits" => Nat.clog 2 (r*(2*k+1)+1)
local_atom "axes" => Fintype.card (Epoch.Cube D)


open RoutingOutputs VPVNP.BurstRAM Evaluator TeamContraction TeamContraction.JointHeader
open BorderVNP.Cube.Physical BorderVNP.Cube.Padding.Banks

/-- The physical grouped directory has its own prepared scanner and allocation on
the controls return, before the later sparse emitter assigns global row numbers. -/
theorem JointSchedule.frozenOriginalReportBeforeDispatch
    (length : r=stretch b.ρ (k+1)) (chart : CoverScale.initialDepth (Epoch.Cube D) r (k+1)=depth+1)
    (history : leaves=(epochCopies S)^epochs sc.τ (k+1)) (copiesAt : copies=TeamScales.width (k+1) sc.α)
    (u : Fin (R+1)) (address frame nports bitWidth : ℕ) :
    let ar := task
    let wordLen := b.physical.word (k+1)
    let saved := source
    let tables := bases address ar.cube.cables ar.cube.cells J
    let ctrl := controlsBase address ar.cube.cables ar.cube.cells J nports
    let directory := ar.bundleLayout frame ctrl J
    let rows := ar.controlRows u.val frame tables.ends ctrl tables.livePairs nports
    let rep := reportLayout ar.before ar.after frame ctrl ar.p.parameters ar.p.siteWidth ar.p.bodyCap ar.cube.stop
    ∀ (cell : Fin J → Fin ar.cube.cells),
    let prog := ar.openInputs u.val frame tables.ends ctrl tables.livePairs nports J bitWidth cell (ReportBundle.header ∘ saved)
    ∀ (counts : ℕ → Fin ar.p.report.gadgets → Fin ar.p.report.countWidth → Bool) {pub : Arg → Word wordLen}
        {mac : TeamOpcode.Macros wordLen 8} {owned : Memory wordLen} {regs : Bank wordLen},
    let middle := grouped directory cell saved (OpenSuffix.hostImage frame (readings owned))
    let orig := directoryCells directory rows rep cell saved middle counts
    ∀ (coord : Fin (ar.cube.n+1)) (description : ℕ) (ret : Returns SignedPrep.controls pub mac regs owned)
        (written : ℕ → ℕ) (supplied : Fin ar.cube.cells → ℕ),
      FrozenControlEntry ar prog frame (pub 0).val ctrl tables.ends wordLen supplied written (readings owned) →
      ar.OpenRoom frame tables.ends ctrl tables.livePairs nports J (2^bitWidth) wordLen →
      (∀ c, supplied c ≤ TeamScales.width (k+1) (1/5)) →
      ∀ {wp wd X P L ticks : ℕ}, ar.FinishWindows r wordLen wp wd digits X P L ticks →
      ∀ {reserve nAxis syms cap sub raw : ℕ} {fields₀ : PositiveFields reserve nAxis syms cap ar.cube.teams ar.dim sub},
      HeaderSeed ar fields₀ pub raw u.val owned →
      ∀ (owner : Fin ar.cube.header.d → ℕ) (demand : ℕ)
        (data : Data ar.cube.n ar.cube.header.d ar.cube.header.blocks ar.cube.b ar.cube.h ar.cube.K ar.cube.s),
      CubePacket.WordPrepared (gadgetLookup ar pub owner u.val demand data) ar.id pub owned →
      (∀ j,(∃ c∈orig,(cell j).val=c.number) →
        (saved j).delivered rep description (OpenSuffix.hostImage frame (readings owned)) ∧ (saved j).SiteRoom rep wordLen description) →
      SiteIntervals orig description ar.cube.cellStride →
      (∀ c∈orig,c.privateWires+c.supplied+c.tailWidth<2^wordLen) →
      (ar.p.siteWidth≤wordLen ∧ ar.p.siteWidth+ar.p.bodyCap<2^wordLen) →
      ∀ {inputs guesses gates : ℕ}, ar.endAddress wordLen inputs guesses gates<2^wordLen →
      PreparedReportInput pub ret.val.2.2 orig ar.after.reportCursor description ∧
        ReportAllocation ar.before ar.after (ar.cube.cellWriter frame ctrl coord) rep orig ar.after.reportCursor := by
  intro ar wordLen saved tables ctrl directory rows rep cell prog counts pub mac owned regs middle orig coord description
    ret written supplied frames room sewn wp wd X P L ticks windows reserve nAxis syms cap sub
    raw fields₀ seed owner demand data deck literals intervals privateFit scanner inputs guesses gates endFit
  have bankRoom (c : Fin ar.cube.cells) : readings owned (tables.ends+2*ar.cube.cables+c.val) ≤ TeamScales.width (k+1) (1/5) :=
    (frames.receive c).le.trans (sewn c)
  have allocated := b.frozenReportDirectory_allocation cube W position origin code sites edges ports channels groups slot
    base bank initial dir headerFactor profile ceiling outputs field dirs length chart history copiesAt cell coord
    (readings owned) counts room frames.placement windows bankRoom
  have prepared := ar.preparedOriginalReportOnReturn cell saved counts coord description ret frames room seed owner demand
    data deck allocated literals intervals privateFit scanner.1 scanner.2 endFit
  exact ⟨prepared,allocated⟩

/-- Construct the two actual input facts for the sparse report clock on the
selected wired seed. The publication supplies the three original size columns,
and the returned team alone selects the owner order and the report bits. -/
theorem JointSchedule.frozenPreparedSourceCells
    (length : r=stretch b.ρ (k+1)) (chart : CoverScale.initialDepth (Epoch.Cube D) r (k+1)=depth+1)
    (history : leaves=(epochCopies S)^epochs sc.τ (k+1)) (copiesAt : copies=TeamScales.width (k+1) sc.α)
    (u : Fin (R+1)) (address frame nports bitWidth : ℕ) :
    let ar := task
    let wordLen := b.physical.word (k+1)
    let saved := source
    let tables := bases address ar.cube.cables ar.cube.cells J
    let ctrl := controlsBase address ar.cube.cables ar.cube.cells J nports
    let directory := ar.bundleLayout frame ctrl J
    let rows := ar.controlRows u.val frame tables.ends ctrl tables.livePairs nports
    let rep := reportLayout ar.before ar.after frame ctrl ar.p.parameters ar.p.siteWidth ar.p.bodyCap ar.cube.stop
    ∀ (cell : Fin J → Fin ar.cube.cells),
    let prog := ar.openInputs u.val frame tables.ends ctrl tables.livePairs nports J bitWidth cell (ReportBundle.header ∘ saved)
    ∀ (counts : ℕ → Fin ar.p.report.gadgets → Fin ar.p.report.countWidth → Bool) {pub : Arg → Word wordLen}
        {mac : TeamOpcode.Macros wordLen 8} {owned : Memory wordLen} {regs : Bank wordLen},
    let middle := grouped directory cell saved (OpenSuffix.hostImage frame (readings owned))
    let orig := directoryCells directory rows rep cell saved middle counts
    ∀ (coord : Fin (ar.cube.n+1)) (description : ℕ) (ret : Returns SignedPrep.controls pub mac regs owned)
        (prof initialMem written after : ℕ → ℕ) (supplied : Fin ar.cube.cells → ℕ),
      NativeEntry ar.cube frame ctrl coord R prof initialMem written →
      FrozenControlEntry ar prog frame (pub 0).val ctrl tables.ends wordLen supplied written (readings owned) →
      ar.OpenRoom frame tables.ends ctrl tables.livePairs nports J (2^bitWidth) wordLen →
      (∀ c : Fin ar.cube.cells,rows.owner after c.val=(ar.cube.receivingOwner frame coord R prof c.val).val) →
      (∀ c, supplied c ≤ TeamScales.width (k+1) (1/5)) →
      ∀ {wp wd X P L ticks : ℕ}, ar.FinishWindows r wordLen wp wd digits X P L ticks →
      ∀ {reserve nAxis syms cap sub raw : ℕ} {fields₀ : PositiveFields reserve nAxis syms cap ar.cube.teams ar.dim sub},
      HeaderSeed ar fields₀ pub raw u.val owned →
      ∀ (owner : Fin ar.cube.header.d → ℕ) (demand : ℕ)
        (data : Data ar.cube.n ar.cube.header.d ar.cube.header.blocks ar.cube.b ar.cube.h ar.cube.K ar.cube.s),
      CubePacket.WordPrepared (gadgetLookup ar pub owner u.val demand data) ar.id pub owned →
      (∀ j,(∃ c∈orig,(cell j).val=c.number) →
        (saved j).delivered rep description (OpenSuffix.hostImage frame (readings owned)) ∧ (saved j).SiteRoom rep wordLen description) →
      SiteIntervals orig description ar.cube.cellStride →
      (∀ c∈orig,c.privateWires+c.supplied+c.tailWidth<2^wordLen) →
      (ar.p.siteWidth≤wordLen ∧ ar.p.siteWidth+ar.p.bodyCap<2^wordLen) →
      ∀ {inputs guesses gates : ℕ}, ar.endAddress wordLen inputs guesses gates<2^wordLen →
      let selected := sourceCells rep cell saved u.val (rows.owner after) (fun c => ar.cube.cellBank+c*ar.cube.cellStride)
        (fun c => initialMem (tables.ends+2*ar.cube.cables+c)) (fun c => initialMem (tables.livePairs+2*nports+c)) counts
      PreparedReportInput pub ret.val.2.2 selected ar.after.reportCursor description ∧
        ReportAllocation ar.before ar.after (ar.cube.cellWriter frame ctrl coord) rep selected ar.after.reportCursor := by
  intro ar wordLen saved tables ctrl directory rows rep cell prog counts pub mac owned regs middle orig coord description
    ret prof initialMem written after supplied entry frames room who sewn wp wd X P L ticks windows reserve nAxis syms cap sub
    raw fields₀ seed owner demand data deck literals intervals privateFit scanner inputs guesses gates endFit selected
  obtain ⟨prepared,allocated⟩ := b.frozenOriginalReportBeforeDispatch cube W position origin code sites edges ports
    channels groups slot base bank initial dir headerFactor profile ceiling outputs field dirs length chart history copiesAt
    u address frame nports bitWidth cell counts coord description ret written supplied frames room sewn windows seed owner
    demand data deck literals intervals privateFit scanner endFit
  have kept : CubeAllocation.HostRetention ar.cube frame initialMem written (readings owned) :=
    ⟨frames.retained.primary,fun i hi lo₁ lo₂ => (frames.retained.lower i hi lo₁ lo₂).trans (entry.low i hi),
      frames.retained.tables⟩
  have spelled : orig=selected := ar.localDirectory_sourceCells u coord cell saved prof initialMem written
    (readings owned) entry kept frames.placement room after who counts
  exact spelled ▸ And.intro prepared allocated

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenIssuedReportReadback.lean
section

/-! # The two actual source inputs of the issued sparse report data -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Cover Packing Packing.DeckGrid PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open Diagonal.ExternalSew Diagonal.CellEntries BorderVNP.Epoch
open TeamScales TeamContraction ParseBatch ParseBatchVerifier Prewire RoutingISA RoutingISA.SignedTaskArena
open DiagonalTallyAllocation DiagonalTallyCellReports VPVNP
open scoped Classical BigOperators BorderVNP.Epoch.Cube

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {sc : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} sc (E+1) dlog Q A B j)
    {k size R r t pins link inner depth J leaves copies : ℕ}
    {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner (k+1) Edge}
    {order : Fin (GridHosts.tileCount (Fintype.card (Epoch.Cube D)) depth) ≃ (Fin (Fintype.card (Epoch.Cube D)) → Deck (depth+2))}
    {state : ParseTable.State (Fin (k+1) × Bool) size}
    (W : WiredWitness G (Fin.last k) D (Fintype.card (Epoch.Cube D)) depth order state)
variable (position : (Fin (Fintype.card (Epoch.Cube D)) → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖≤1})
    (origin : Fin J ≃ Fin leaves × (Fin (Fintype.card (Epoch.Cube D)) → Deck (depth+2)))
    (code : PairedParameters k size ↪ ℕ) {ns ne np qe qa : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (channels : ((Fin (Fintype.card (Epoch.Cube D)) → Deck (depth+2)) × Direction (Fintype.card (Epoch.Cube D))) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount (Fintype.card (Epoch.Cube D)) depth) ↪ Fin qa)
    (slot base : Fin J → ℕ) (bank : Fin J → ℕ → Bool)
    (initial : TeamContraction.ProcessorSlots.StartupArena) (dir : Directory.Layout)
    (headerFactor profile ceiling outputs field : ℕ) (dirs : GeometryDirectories)
local_atom "source" => fun j : Fin J =>
  W.seedUseBundle position code sites edges ports channels groups (origin j).2 (slot j) (base j) copies (bank j)
local_atom "task" =>
  b.frozenSignedTask cube (k+1) k size headerFactor initial dir profile ceiling outputs field dirs

open FiniteEvaluator ReportDirectory
variable {frame ctl team offsets live nports bitWidth : ℕ}
local_atom "w" => b.physical.word (k+1)
local_atom "digits" => Nat.clog 2 (r*(2*k+1)+1)
local_atom "axes" => Fintype.card (Epoch.Cube D)


open RoutingOutputs VPVNP.BurstRAM Evaluator TeamContraction TeamContraction.JointHeader
open BorderVNP.Cube.Physical BorderVNP.Cube.Padding.Banks

open Evaluator.ScheduleClock

/-- Read the actual compact native report and the recovered source candidates on the same team. Both the packet issuer and the consuming argument clock receive their own prepared input, allocation and exact supplemental stream. -/
theorem JointSchedule.frozenIssuedReportReadback
    (length : r=stretch b.ρ (k+1)) (chart : CoverScale.initialDepth (Epoch.Cube D) r (k+1)=depth+1)
    (history : leaves=(epochCopies S)^epochs sc.τ (k+1)) (copiesAt : copies=TeamScales.width (k+1) sc.α)
    (u : Fin (R+1)) (address frame nports bitWidth : ℕ) :
    let ar := task
    let wordLen := b.physical.word (k+1)
    let saved := source
    let tables := bases address ar.cube.cables ar.cube.cells J
    let ctrl := controlsBase address ar.cube.cables ar.cube.cells J nports
    let directory := ar.bundleLayout frame ctrl J
    let rows := ar.controlRows u.val frame tables.ends ctrl tables.livePairs nports
    let rep := reportLayout ar.before ar.after frame ctrl ar.p.parameters ar.p.siteWidth ar.p.bodyCap ar.cube.stop
    ∀ (cell : Fin J → Fin ar.cube.cells),
    let prog := ar.openInputs u.val frame tables.ends ctrl tables.livePairs nports J bitWidth cell (ReportBundle.header ∘ saved)
    ∀ (counts : ℕ → Fin ar.p.report.gadgets → Fin ar.p.report.countWidth → Bool) {pub : Arg → Word wordLen}
        {mac : TeamOpcode.Macros wordLen 8} {owned : Memory wordLen} {regs : Bank wordLen},
    let middle := grouped directory cell saved (OpenSuffix.hostImage frame (readings owned))
    let orig := directoryCells directory rows rep cell saved middle counts
    ∀ (coord : Fin (ar.cube.n+1)) (description : ℕ) (ret : Returns SignedPrep.controls pub mac regs owned)
        (prof initialMem written after : ℕ → ℕ) (supplied : Fin ar.cube.cells → ℕ),
      NativeEntry ar.cube frame ctrl coord R prof initialMem written →
      FrozenControlEntry ar prog frame (pub 0).val ctrl tables.ends wordLen supplied written (readings owned) →
      ar.OpenRoom frame tables.ends ctrl tables.livePairs nports J (2^bitWidth) wordLen →
      (∀ c : Fin ar.cube.cells,rows.owner after c.val=(ar.cube.receivingOwner frame coord R prof c.val).val) →
      (∀ c, supplied c ≤ TeamScales.width (k+1) (1/5)) →
      ∀ {wp wd X P L ticks : ℕ}, ar.FinishWindows r wordLen wp wd digits X P L ticks →
      ∀ {reserve nAxis syms cap sub raw : ℕ} {fields₀ : PositiveFields reserve nAxis syms cap ar.cube.teams ar.dim sub},
      HeaderSeed ar fields₀ pub raw u.val owned →
      ∀ (owner : Fin ar.cube.header.d → ℕ) (demand : ℕ)
        (data : Data ar.cube.n ar.cube.header.d ar.cube.header.blocks ar.cube.b ar.cube.h ar.cube.K ar.cube.s),
      CubePacket.WordPrepared (gadgetLookup ar pub owner u.val demand data) ar.id pub owned →
      (∀ j,(∃ c∈orig,(cell j).val=c.number) →
        (saved j).delivered rep description (OpenSuffix.hostImage frame (readings owned)) ∧ (saved j).SiteRoom rep wordLen description) →
      SiteIntervals orig description ar.cube.cellStride →
      (∀ c∈orig,c.privateWires+c.supplied+c.tailWidth<2^wordLen) →
      (ar.p.siteWidth≤wordLen ∧ ar.p.siteWidth+ar.p.bodyCap<2^wordLen) →
      ∀ {inputs guesses gates : ℕ}, ar.endAddress wordLen inputs guesses gates<2^wordLen →
      let selected := sourceCells rep cell saved u.val (rows.owner after) (fun c => ar.cube.cellBank+c*ar.cube.cellStride)
        (fun c => initialMem (tables.ends+2*ar.cube.cables+c)) (fun c => initialMem (tables.livePairs+2*nports+c)) counts
      ∀ (canonical : List (ReportCell rep)), SignedPrep.SameReportCells orig canonical →
      let atCell := sourceCell rep cell saved (fun c => ar.cube.cellBank+c*ar.cube.cellStride)
        (fun c => initialMem (tables.ends+2*ar.cube.cables+c)) (fun c => initialMem (tables.livePairs+2*nports+c)) counts
      let submitted := visitedReportRows rows after atCell
      PreparedReportInput pub ret.val.2.2 selected ar.after.reportCursor description ∧
        ReportAllocation ar.before ar.after (ar.cube.cellWriter frame ctrl coord) rep selected ar.after.reportCursor ∧
        PreparedReportInput pub ret.val.2.2 canonical ar.after.reportCursor description ∧
        ReportAllocation ar.before ar.after (ar.cube.cellWriter frame ctrl coord) rep canonical ar.after.reportCursor ∧
        ar.before.tailWidths=rep.tailWidths ∧ seedExtras canonical ar.after.reportCursor=seedExtras submitted ar.after.reportCursor := by
  intro ar wordLen saved tables ctrl directory rows rep cell prog counts pub mac owned regs middle orig coord description
    ret prof initialMem written after supplied entry frames room who sewn wp wd X P L ticks windows reserve nAxis syms cap sub
    raw fields₀ seed owner demand data deck literals intervals privateFit scanner inputs guesses gates endFit selected
    canonical same atCell submitted
  have actual := b.frozenPreparedSourceCells cube W position origin code sites edges ports channels groups slot
    base bank initial dir headerFactor profile ceiling outputs field dirs length chart history copiesAt u address frame nports bitWidth
    cell counts coord description ret prof initialMem written after supplied entry frames room who sewn windows seed owner demand
    data deck literals intervals privateFit scanner endFit
  have kept : CubeAllocation.HostRetention ar.cube frame initialMem written (readings owned) :=
    ⟨frames.retained.primary,fun i hi lo₁ lo₂ => (frames.retained.lower i hi lo₁ lo₂).trans (entry.low i hi),
      frames.retained.tables⟩
  have spelling : orig=selected := ar.localDirectory_sourceCells u coord cell saved prof initialMem written
    (readings owned) entry kept frames.placement room after who counts
  have sourceSame : SignedPrep.SameReportCells selected canonical := spelling ▸ same
  have ordered : submitted=selected := visitedReportRows_scan rows after atCell
  exact ⟨actual.1,actual.2,sourceSame.source_seed actual.1,sourceSame.source_allocation actual.2,rfl,
    ordered.symm ▸ (sourceSame.seedExtras_eq actual.2).symm⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarReportReadbackAt.lean
section

/-! # Both native report readbacks at an original selected history and physical team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

universe u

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
local_atom "plan₁" => cal.seed.choose
local_atom "W₁" => cal.frozenWitness
local_atom "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local_atom "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local_atom "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local_atom "number₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local_atom "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local_atom "x₁" => fun _ : Unit => false

local_atom "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local_atom "selectedSites" => cal.frozenSites grid qpos position chart reader chargeFit
local_atom "table₁" => (located₁).raw.reserve ceiling₁
local_atom "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local_atom "fresh₁" => (initial₁).next+7*(directory₁).candidates
local_atom "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local_atom "P₁" => (signedProgram (cube.cubeID paid)).program
local_atom "free₁" => (selectedSites).enrichedFree prog₁ P₁ (l+1) ec₁ ℓ₁
local_atom "geoSeed" => ((plan₁).execute tape₁ order₁ position Unit).choose
local_atom "arenaBase" =>
  Allocation.stop ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁ w₁

open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyCellReports CellMacro.Generator
open Shortening.PublicCapacity Diagonal.CellEntries

local_atom "frame₁" => fun u : Fin (R₁+1) => ((selectedSites).publicWords u 0).val
local_atom "scalarIDs" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local_atom "ids" => (Fintype.equivFin (scalarIDs)).toEmbedding.trans Fin.valEmbedding
local_atom "labelIDs" => (ParseTable.numberedLabelEquiv ord l size₁).toEmbedding.trans Fin.valEmbedding
local_atom "bounds" => cal.frozenSpliceBounds grid
local_atom "seeds" => fun t i z => ((ExternalSew.RowTrace.seedNumber S (d₁+1) t i) z).val
local_atom "words" => (geoSeed).eval x₁
local_atom "matrices" => (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F
local notation3 (prettyPrint := false) "leafAt(" vs ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ vs x₁
local notation3 (prettyPrint := false) "histAt(" vs ")" => (packHistory (leafAt(vs)) (plan₁).compiled.machine.epoch T₁).Index
local notation3 (prettyPrint := false) "coreAt(" vs "," h ")" =>
  (plan₁).signedCoreDirectory prog₁ (geo₁).fits W₁ position labelIDs sites₁ edges₁ ports₁ vs
    words (leafAt(vs)).property seeds free₁ grid.count (Sum.inl : paid.Entry → scalarIDs) ids
    (bounds).2.1 h cube scales.α ξ₁ (bounds).1 (geo₁).literalSize (bounds).2.2 number₁ (selectedTask).p.privateGap
local_atom "calcOrigin" =>
  Allocation.dest ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁
local_atom "cells₁" => Fintype.card (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local_atom "arena₁" => (RoutingISA.CubeArena.selectedSizes arenaBase
  (BorderVNP.Cube.alphabet scales.α (l+1)) ((R₁+1)*TeamScales.exterior ξ₁ r₁ (l+1))
  cells₁ ((boundary S (d₁+1) T₁).edges+4*((R₁+1)*CoverScale.sites (Cube D) (d₁+1)))
  (dir₁).candidates (R₁+1) r₁ (l+1) cap₁).selected cube.pred cube.b cube.h cube.copies cube.width
local_atom "task₁" => SignedTaskArena.Layout.mk arena₁ (cube.cubeID paid) (selectedTask).p
local notation3 (prettyPrint := false) "ctl(" o ")" => Packing.RoutingOutputs.controlsBase o (arena₁).cables cells₁
  (dir₁).entries ((R₁+1)*tiles)
local notation3 (prettyPrint := false) "report(" fr "," o ")" =>
  DiagonalTallyAllocation.reportLayout (task₁).before (task₁).after fr (ctl(o))
    (task₁).p.parameters (task₁).p.siteWidth (task₁).p.bodyCap (arena₁).stop
local notation3 (prettyPrint := false) "rowsAt(" vs "," h "," rt "," o ")" =>
  (plan₁).signedReceivedRows prog₁ (geo₁).fits W₁ position labelIDs sites₁ edges₁ ports₁ vs
    words (leafAt(vs)).property seeds free₁ grid.count (Sum.inl : paid.Entry → scalarIDs) ids
    (bounds).2.1 h cube scales.α ξ₁ (bounds).1 (geo₁).literalSize (bounds).2.2 number₁
    (selectedTask).p arenaBase cap₁ (fun _ => (initial₁).frame) (fun _ => o) (Subtype.val rt)


open RoutingISA.Evaluator.SignedPrep DiagonalTallyAllocation RoutingISA.Evaluator.ScheduleClock VPVNP.BurstRAM
open Packing.RoutingOutputs EnrichedOuter Diagonal.ExternalSew.RowTrace

local notation3 (prettyPrint := false) "bundleAt(" vs "," h ")" =>
  (plan₁).signedReportBundle prog₁ (geo₁).fits W₁ position labelIDs sites₁ edges₁ ports₁ vs words
    (leafAt(vs)).property seeds free₁ grid.count (Sum.inl : paid.Entry → scalarIDs) ids (bounds).2.1 h
    cube scales.α ξ₁ (bounds).1 (geo₁).literalSize (bounds).2.2 number₁ (selectedTask).p arenaBase cap₁
local notation3 (prettyPrint := false) "homeAt(" vs "," h ")" =>
  (plan₁).signedReportHome prog₁ (geo₁).fits W₁ position labelIDs sites₁ edges₁ ports₁ vs words
    (leafAt(vs)).property seeds free₁ grid.count (Sum.inl : paid.Entry → scalarIDs) ids (bounds).2.1 h
    cube scales.α ξ₁ (bounds).1 (geo₁).literalSize (bounds).2.2 number₁ (selectedTask).p
local_atom "nports" => (R₁+1)*tiles

/-- The frozen field writer and its selected original history enumerate the same cells. -/
theorem SignedCalendarAt.frozenIssuedReportCellCount : (selectedTask).cube.cells=cells₁ := by
  change CoverScale.sites (Cube D) (EnrichedOuter.depth S _ T₁)=_
  rw [grid.depth_eq]
  rfl

local notation3 (prettyPrint := false) "nativeReadback(" vs "," hist₀ "," uu "," storedBits "," width₀ ")" =>
  (let field := bundleAt(vs,hist₀)
  let roster := (descriptionOrder (leafAt(vs)).val.pack ((fan S)^T₁) tiles J₁ rfl (order₁)).trans
    (Equiv.sigmaEquivProd (Fin ((fan S)^T₁)) (Fin axes → Deck (d₁+2)))
  let columns := (groupedGridRows tape₁ axes d₁ order₁ position copies₁).edge
  let group := (Equiv.refl (Fin tiles)).toEmbedding
  let counted := cal.frozenIssuedReportCellCount grid qpos position chart reader chargeFit
  let home := fun j : Fin J₁ => Fin.cast counted.symm (homeAt(vs,hist₀) j)
  b.frozenIssuedReportReadback cube (copies:=copies₁) W₁ position roster labelIDs sites₁ edges₁ ports₁
    columns group (fun j => (field j).header.siteSlot) (fun j => (field j).header.boxBase) storedBits
    initial₁ dir₁ header cap₁ ceiling₁ (located₁).outputs w₁ (located₁).directories rfl
    grid.depth_eq.symm rfl rfl uu origin₁ (((selectedSites).publicWords uu 0).val) nports width₀ home)

set_option maxHeartbeats 3500000 in
/-- Run the original scanner and allocator on one actual frozen calendar.
The source entries, old box bases, reserved absolute slot addresses and
their reduced receiver come from the selected history. The two chronological
report streams can be read on any genuine return of the native controls. -/
theorem SignedCalendarAt.frozenReportReadbackAt
    (values : matrices) (hist : histAt(values)) (u : Fin (R₁+1))
    (bank : Fin J₁ → ℕ → Bool) (headerBits : ℕ) :
    type_of% (nativeReadback(values,hist,u,bank,headerBits)) :=
  nativeReadback(values,hist,u,bank,headerBits)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalOriginalDispatchReportReadback.lean
section

/-! # The actual original and submitted rosters at one reached dispatch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM ScheduleClock SignedTaskArena DiagonalTallyAllocation DiagonalTallyCellReports
open DiagonalTallyCellReports.ReportDirectory FiniteEvaluator FragmentRows TeamContraction
open BorderVNP.Cube Packing.RoutingOutputs

variable {R bundles ports bits w : ℕ} (a : SignedTaskArena.Layout) (u : Fin (R+1)) (address : ℕ)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {regs : Bank w} {memory : Memory w}
    (V : SignedPrep.Visits a.id pub mac regs memory)
    (host : Fin bundles → Fin a.cube.cells) (payload : Fin bundles → ReportBundle)
    (digits : ℕ → Fin a.p.report.gadgets → Fin a.p.report.countWidth → Bool)
    (coord : Fin (a.cube.n+1)) (description : ℕ)

set_option quotPrecheck false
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
local_atom "original" => directoryCells directory rows layout₀ host payload middle digits
local_atom "f" => FragmentRows.Layout.fromFrame frame (readings V.reports.val.2.2)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 6000 in
/-- An independently prepared original directory fixes the actual emitted owners.
Reading the chronological submitted rows at that emitter gives the exact
prepared inputs, allocations and supplemental streams needed by both the
native packet constructor and the prefix clock. -/
theorem Visits.reportsAtDispatch {prof initial written : ℕ → ℕ} {supplied : Fin a.cube.cells → ℕ}
    (entry : NativeEntry a.cube frame ctl coord R prof initial written)
    (frames : FrozenControlEntry a prog frame frame ctl (tbl).ends w supplied written owned)
    (room : a.OpenRoom frame (tbl).ends ctl (tbl).livePairs ports bundles (2^bits) w)
    (seed : PreparedReportInput pub control original a.after.reportCursor description)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter frame ctl coord) layout₀ original a.after.reportCursor)
    (canonical : List (ReportCell layout₀)) (same : SameReportCells original canonical)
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
  intro after base sup size selected byCell submitted
  have keep : CubeAllocation.HostRetention a.cube frame initial written owned :=
    ⟨frames.retained.primary,fun i hi lo₁ lo₂ => (frames.retained.lower i hi lo₁ lo₂).trans (entry.low i hi),
      frames.retained.tables⟩
  have who := V.receivingOwners_at_native_emission a host (ReportBundle.header ∘ payload) coord room frames.placement
    frames.ready seed alloc emitted ptr entry keep
  have spell : original=selected := a.localDirectory_sourceCells u coord host payload prof initial written owned entry
    keep frames.placement room after who digits
  have chosenSeed : PreparedReportInput pub control selected a.after.reportCursor description := spell ▸ seed
  have chosenAlloc : ReportAllocation a.before a.after (a.cube.cellWriter frame ctl coord) layout₀ selected a.after.reportCursor :=
    spell ▸ alloc
  have sourceSame : SameReportCells selected canonical := spell ▸ same
  have chrono : submitted=selected := visitedReportRows_scan rows after byCell
  exact ⟨chosenSeed,chosenAlloc,same.source_seed seed,same.source_allocation alloc,rfl,
    chrono.symm ▸ (sourceSame.seedExtras_eq chosenAlloc).symm⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalRegisteredWriterFacts.lean
section

/-! # The writer certificate on the exact registered source -/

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

/-- The writer returned by the selected lookup has the publication frame's
directory, both placements, owner map, group map and pin addresses. -/
theorem PreparationFrame.SelectedLookupSites.returnedSiteWriters
    {F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back)}
    {evidence : ∀ (x : HeaderExterior skeleton header) (u : Fin (R+1)), atSite(x,u) → Prop}
    (chosen : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
      pub mac reg mem host key sizes N cell label recv amount wire same evidence) (x : HeaderExterior wire header) (u : Fin (R+1)) :
    ReturnedWriters task.cube F.dataDir F.privatePlacement F.livePlacement F.cellOwner decl F.group
      (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u)) (chosen.returnedSite x u).receipt.history := by
  have p := chosen.projection
  rw [p.directory,p.privatePairs,p.livePairs,p.owned,p.groupNumber,p.input,p.column,p.reference]
  exact (chosen.returnedSite x u).receipt.done

end TeamContraction

end BorderVNP
end Computability
end OAI

end
