-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.FragmentTaskDirectoryFields
import OAI.Computability.BorderVNP.DiagonalChargedPostProjection
import OAI.Computability.BorderVNP.DiagonalCalendarCheckedOperation
import OAI.Computability.BorderVNP.DiagonalIssuedJointCharge
import OAI.Computability.BorderVNP.FiniteEvaluatorSignedPublicEntries
import OAI.Computability.BorderVNP.DiagonalRoutedSourceReports
import OAI.Computability.BorderVNP.DiagonalSourceReportVisitWords
import OAI.Computability.BorderVNP.RoutingISASignedPrepReportDirectory
import OAI.Computability.BorderVNP.DiagonalNativeTimedReaderSites
import OAI.Computability.BorderVNP.DiagonalRoutedProposalGeometry
import OAI.Computability.BorderVNP.DiagonalSignedReceivedSupplyRoom
import OAI.Computability.BorderVNP.DiagonalRoutedReportCutSupport
import OAI.Computability.BorderVNP.DiagonalReferenceDeclaredGroup
import OAI.Computability.BorderVNP.DiagonalSignedDictionaryRoom
import OAI.Computability.BorderVNP.DiagonalCompletedReader

set_option cleanup.letToHave false
set_option Elab.async true

-- OAI/Computability/BorderVNP/DiagonalIssuedSupportedReader.lean
section

/-! # Reader operands on every supported return from a measured source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube Diagonal

section Sources

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (gen : Fragment IO) (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)

local_atom "U" => fun x u => (B x u).start
local_atom "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)
local_atom "active" => PinStart.preCallSupport U id

variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B)

variable {gen id G pub reg pin L headerWidth code args fixed hw size base fit B}

local_atom "Bare" =>
  ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id))
local_atom "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
include decoder in
/-- The reader words observed on each reconstructed bare source survive on
every supported prefix of the same boot and continuation. -/
theorem PreparedHistoryDecoder.supportedReaderKept
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ active ext}) (u : Fin (R+1)),
      let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id gen n (pub u) mac node.start.bank node.memory node.pins node.used limit)
    (A : StartupArena) (entryWords indexBits : ℕ) (u : Fin (R+1))
    (observed : ∀ f : Issued, let z := routedBareTuple routed f
      let b := B z.1 u
      ReaderKept A entryWords indexBits b.memory (b.pins (z.2 u).1).val.2.2 (z.2 u).2.val.2.2)
    (z : JointBeforeCells (supportedTeam id B limit burst room next)) :
    let b := B ⟨z.1.val,z.1.property.1⟩ u
    ReaderKept A entryWords indexBits b.memory (b.pins (z.2 u).1).val.2.2 (z.2 u).2.val.2.2 := by
  let predicate := fun y : Bare => let b := B y.1 u
    ReaderKept A entryWords indexBits b.memory (b.pins (y.2 u).1).val.2.2 (y.2 u).2.val.2.2
  exact decoder.issuedNative routed predicate observed ⟨⟨z.1.val,z.1.property.1⟩,z.2⟩

end Sources

section Charged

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

local_atom "U" => fun x u => (B x u).start
local_atom "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local_atom "active" => PinStart.preCallSupport U id

variable (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

local_atom "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
include decoder in
/-- The measured post of the clock protects the same reader on a supported
return. The decoder fixes the heterogeneous bare prefix types before its
routed source and the later continuation are instantiated. -/
theorem PreparedHistoryDecoder.supportedKeptOfChargedPost
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ active ext}) (u : Fin (R+1)),
      let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id SparseExterior.driver n (pub u) mac node.start.bank node.memory node.pins node.used limit)
    (task : SignedTaskArena.Layout) (A : StartupArena) (entryWords indexBits : ℕ) (u : Fin (R+1))
    {budget tallyDim subt publicCost localCost finishCost readCost : ℕ}
    (post : ∀ f : Issued, let z := routedBareTuple routed f
      PinStart.ChargedPost id (fun v => (B z.1 v).start) budget task A entryWords indexBits
        tallyDim subt publicCost localCost finishCost readCost z.2 u)
    (z : JointBeforeCells (supportedTeam id B limit burst room next)) :
    let b := B ⟨z.1.val,z.1.property.1⟩ u
    ReaderKept A entryWords indexBits b.memory (b.pins (z.2 u).1).val.2.2 (z.2 u).2.val.2.2 :=
  decoder.supportedReaderKept routed limit burst room next A entryWords indexBits u (fun f => (post f).2.1) z

end Charged

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedSupportedKept.lean
section

/-! # The reader words on the original routed family of a frozen seed -/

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
set_option maxHeartbeats 3200000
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
local_atom "mass" => initialMass (D:=D) (k+1) r d copies header
local_atom "budget" => boundaryBudget S mass
local_atom "word₀" => 60*logWidth r (k+1)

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
local_atom "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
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
variable (arenaBase profileBits : ℕ)
variable (frame origin : Fin (R+1) → ℕ)

open VPVNP.BurstRAM TeamContraction.ProcessorSlots Routing CellMacro.Generator RoutingISA.CompactMachine
local_atom "Hist" => (packHistory leaf plan.compiled.machine.epoch T).Index
local notation3 (prettyPrint := false) "core(" h ")" => plan.signedCoreDirectory (R := R) (r := r) (pins := pins) (link := link) (k := k) (d := d) (a := a) (regs := regs) (rw := rw) (ec := ec) (width := width) (s := s) (copies := copies) (T := T) (header := header) (work := work) p fit W position code
  sites edges ports table words good seeds free count pos num hp h cube α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "recv(" h "," v ")" => plan.signedReceivedRows (R := R) (r := r) (pins := pins) (link := link) (k := k) (d := d) (a := a) (regs := regs) (rw := rw) (ec := ec) (width := width) (s := s) (copies := copies) (T := T) (header := header) (work := work) p fit W position code
  sites edges ports table words good seeds free count pos num hp h cube α ξ calibrated lit hd number parameters
  arenaBase profileBits frame origin v
local_atom "routes" => fun h : Hist => (core(h)).Route cube.width
local_atom "proposals" => fun (_ : Fin pins → Bool) (h : Hist) (v : (core(h)).Route cube.width) =>
  (u : Fin (R+1)) → ReportAssignments ((recv(h,v.val)).cells u)

variable {clockWidth headerCap tallyWidth columns : ℕ} (pub : Fin (R+1) → Arg → Word clockWidth)
    (reg : Fin (R+1) → Bank clockWidth) (args : Fin (R+1) → UnitAddresses) (readerPin : Fin pins → Bool)
    (layout : WireLayout (R+1) r link) (fixed : Block (R+1)) (hw : 0<clockWidth)
    (agreeWidth : ∀ u, (args u).header = layout.header) (base : Fin (R+1) → ℕ)
local_atom "headers" => JointHeader.PositiveFields.width profileBits cube.pred
  (BorderVNP.Cube.alphabet α (k+1)) headerCap (R+1) columns tallyWidth
local_atom "claims" => Fin ((R+1)*columns*tallyWidth) → Bool
local_atom "domains" => PreparedFields (Fin pins → Bool) Hist claims routes proposals

set_option cleanup.letToHave false in
/-- The measured post on a frozen seed's physical proposal and core route
protects the reader words on its original supported continuation. -/
theorem signedSupportedKeptOnIssued (hdr : layout.header=headers)
    (room : ∀ u, ((G₁).transferFrame u (args u).header (args u).dst).Fits clockWidth (base u))
    (enc : Hist ↪ (Fin profileBits → Bool))
    (B₀ : (z : {ext // PositiveExterior G₁ args readerPin clockWidth ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G₁ pub reg args readerPin z.val u)
    (decoder : BootedPinStart.PreparedHistoryDecoder SparseExterior.driver (cube.cubeID e) G₁ pub reg
      readerPin layout hdr enc args fixed hw agreeWidth base room B₀) :
    let U := fun z u => (B₀ z u).start
    let ib := fun u => (args u).ibase
    let hb := fun u => (args u).hbase
    let sb := fun u => (args u).starbase
    let mac := TeamSiteEvents.macros (w := clockWidth) (siteLibrary SparseExterior.driver) (nativeClock (k+1))
    ∀ (limit burst : ℕ) (privateRoom : TeamScales.width (k+1) (1/2) ≤ burst)
      (next : ∀ (z : {ext // PositiveExterior G₁ args readerPin clockWidth ext ∧ PinStart.preCallSupport U (cube.cubeID e) ext})
        (u : Fin (R+1)), let team := B₀ ⟨z.val,z.property.1⟩ u
        PositiveContinuation (cube.cubeID e) SparseExterior.driver (k+1) (pub u) mac team.start.bank team.memory team.pins team.used limit)
      (routed : ∀ i (q : Hist) (claim : claims),
      (Σ c : Broadcast cube.pred (BorderVNP.Cube.alphabet α (k+1)) headerCap,
        ParsedPreCall G₁ args readerPin layout fixed hw agreeWidth base room hdr U ib hb sb (fun _ _ => rfl)
          (cube.cubeID e) i ⟨enc q,c,claim⟩) ≃ Σ v : routes q, proposals i q v)
      (taskAt : SignedTaskArena.Layout) (A₀ : StartupArena) (entryWords indexBits : ℕ) (u : Fin (R+1))
      {argumentCost tallyDim subt pubCost locCost finCost readCost : ℕ}
      (_ : ∀ f : domains,
        let z := BootedPinStart.routedBareTuple
          («gen»:=SparseExterior.driver) (id:=cube.cubeID e) (G:=G₁) (pub:=pub) (reg:=reg) (pin:=readerPin)
          (L:=layout) (headerWidth:=hdr) (code:=enc) (args:=args) (fixed:=fixed) (hw:=hw) (size:=agreeWidth)
          (base:=base) (fit:=room) (B:=B₀) (Route:=routes) (Report:=proposals) routed f
        PinStart.ChargedPost (cube.cubeID e) (fun v => (B₀ z.1 v).start) argumentCost taskAt A₀ entryWords indexBits
          tallyDim subt pubCost locCost finCost readCost z.2 u)
      (z : JointBeforeCells (BootedPinStart.supportedTeam (cube.cubeID e) B₀ limit burst privateRoom next)),
      let b := B₀ ⟨z.1.val,z.1.property.1⟩ u
      ReaderKept A₀ entryWords indexBits b.memory (b.pins (z.2 u).1).val.2.2 (z.2 u).2.val.2.2 := by
  intro U ib hb sb mac limit burst privateRoom next routed taskAt A₀ entryWords indexBits u
    argumentCost tallyDim subt pubCost locCost finCost readCost post z
  exact decoder.supportedKeptOfChargedPost (Route:=routes) (Report:=proposals) routed limit burst privateRoom next
    taskAt A₀ entryWords indexBits u post z

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedReceivedFinish.lean
section

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # The signed tally receipt on the actual owned report tape and final prepared state -/

namespace Cube.Physical.NativeLedger

open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyRAM DiagonalTallyAllocation
open DiagonalTallyMaterialize DiagonalTallyCellReports RoutingISA DiagonalResidueRAM
open TeamContraction.ProcessorSlots TeamContraction.JointHeader TeamContraction.JointHeader.PositiveFields
open RoutingISA.SignedTaskArena RoutingISA.Evaluator FiniteEvaluator NativeAssignments
open scoped BigOperators Classical

variable {D B w : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    (sa : SignedTaskArena.Layout) (pub : Arg → Word w) (control fieldWidth bodyCap : ℕ)
set_option quotPrecheck false
local_atom "layout" => reportLayout sa.before sa.after (Fin.val (pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop
local_atom "gadgets" => sa.p.report.gadgets
local_atom "nteams" => sa.cube.teams
variable {cell : N.Site → Fin sa.cube.cells}
    (slot : LiveBit N cell ↪ Slot sa.cube.n sa.cube.header.d sa.cube.header.blocks (sa.cube.h*sa.cube.b))
    (tags : N.Tables (Entry (Fin sa.p.parameters) (Fin sa.p.report.gadgets))) (x : Ports bits)
    (id : TableEntry sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s → Fin sa.p.report.gadgets)
    (words : PowerWords (Fin sa.cube.teams) (Fin sa.p.parameters) (Fin sa.p.report.gadgets) B N tags)
    (label : Fin sa.cube.cells → Label (sa.cube.n+1) sa.cube.header.d) (team : Fin sa.cube.header.d → Fin sa.cube.teams)
    (a : Path N cell sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.K sa.cube.s)
    (rc : ReceivedRows (fun _ : Fin sa.cube.teams => reportLayout sa.before sa.after (Fin.val (pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop) sa.cube.cells)
    (hosts : ∀ j : (u : Fin sa.cube.teams) × Fin (rc.cells u).length, pathCellOwner label team a (rc.order j)=j.1)
    (t : Fin sa.cube.teams) (tapes : ∀ u : Fin sa.cube.teams, ReportTape (rc.cells u))
    (uses : PowerSlot (Fin sa.cube.teams) (Fin sa.p.parameters) B → UseRead)
    (cells : ∀ c : Fin sa.cube.cells, CellRead {v : N.Site // cell v=c} sa.p.report.gadgets)
    (packets : Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks × Vertex (sa.cube.n+1) → PacketRead)

local_atom "stream" => fun (u : Fin nteams) (j : ℕ) => if h : j<(reportBits (rc.cells u)).length then tapes u ⟨j,h⟩ else false
local_atom "reports" => rc.reportedWithTape stream (fun _ => 0)
local_atom "order" => rc.ledgerOrder tags words label team a hosts t
local_atom "ordering" => Orders.withNativeVertices tags words label team a t order
local_atom "tablePosition" => fun (_ : Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks) => id
local_atom "rows" => physicalRow slot tags x tablePosition words label team a
local_atom "cs" => teamReports tags words label team a t ordering reports
local_atom "cursor" => sa.after.reportCursor
local_atom "data" => pathBanks a sa.cube.header.packetBase sa.cube.singleBank
local_atom "X" => gadgetLookup sa pub (Fin.val ∘ team) t.val D data

variable {reserve axes groups cap width : ℕ} (A : StartupArena)
    (p : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width)
local_atom "raw" => rawAddress A reserve axes groups cap

include packets

set_option synthInstance.maxSize 4000
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

/-- On every genuine preparatory path, the selected cube IDs, cell operand count
and prepared arrays come from that return itself. The compact ordinal order
also identifies its report tape with this mathematical path's retained rows. -/
theorem receivedFinish {banks : CellBanks.Layout} (mac : TeamOpcode.Macros w 8) {s : Bank w} {m : Memory w}
    (V : SignedPrep.Visits sa.id pub mac s m) {description : ℕ}
    (seed : PreparedReportInput pub V.controls.val.2.2 (rc.cells t) cursor description)
    (tape : tapes t=(reportReturnEquiv seed mac V.controls.val.2.1).symm V.reports)
    (alloc : ReportAllocation sa.before sa.after banks layout (rc.cells t) cursor)
    (bankStart : banks.bankStart=sa.cube.cellBank) (bankCount : banks.cells=sa.cube.cells)
    (bankStride : banks.stride=sa.cube.cellStride) (frame : (pub 0).val=A.frame)
    (parsed : HeaderSeed sa p pub raw t.val V.arguments.val.2.2)
    (deck : CubePacket.WordPrepared X sa.id pub V.owned.val.2.2)
    (H : OpenSuffix.Inputs) (openPlace : OpenSuffix.Placement H sa.cube sa.before (pub 0).val (readings V.owned.val.2.2))
    (openReady : OpenSuffix.Ready H (pub 0).val (readings V.owned.val.2.2) w)
    (wpos : 0<w) (reportDim : sa.dim≤2^w) (reportWidth : (layout).countWidth≤w)
    (marks : ∀ c∈rc.cells t, ∀ b∈c.bundles, ∀ g∈b.positions, g.parameter<2^w ∧ g.place<w)
    (offsets ctl live ports : ℕ)
    (sortedLo : (pub 0).val+112≤ sa.p.sorted) (sortedHi : sa.p.sorted+sa.p.padded≤ sa.cube.header.packetBase)
    (ctlLo : (pub 0).val+112≤ctl) (ctlHi : ctl+37≤ sa.cube.header.packetBase)
    {u v k : ℕ} (place : sa.SparsePlacement (pub 0).val ctl)
    (fit : (FragmentRows.Layout.fromFrame (pub 0).val (readings V.reports.val.2.2)).Fits w (readings V.reports.val.2.2))
    (pointer : readings V.reports.val.2.2 ((pub 0).val+92)=ctl)
    (controls : ∀ j : Fin 37, readings V.reports.val.2.2 (ctl+j.val)=sa.controls j.val)
    (nc : (FragmentRows.Layout.fromFrame (pub 0).val (readings V.reports.val.2.2)).host.count=sa.cube.cables)
    (nr : readings V.reports.val.2.2 ((pub 0).val+9)≤ sa.cube.maxRows) (cc : readings V.reports.val.2.2 ((pub 0).val+11)=sa.cube.cells)
    {Orig : Type} (placed : ℕ → CellPacket.Placed Orig) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (production : let parts := (ScheduleClock.argumentVisitsEquiv pub mac V.reports.val.2.1 V.reports.val.2.2).symm V.arguments
      ∃ src : ScheduleClock.SparseCallInput pub parts.2.1.val.2.2, ScheduleClock.ProducedRoster sa
        (sa.controlRows t.val (pub 0).val offsets ctl live ports) (readings parts.1.val.2.2) placed geom extra src)
    (codes : ∀ e,sa.id e=(id e).val)
    (vertexCap : (X).frame.count≤ sa.p.report.vertices)
    (digitsFit : Tally.argumentWidth sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s≤ sa.p.report.cubeWidth)
    (headerSize : A.header=PositiveFields.width reserve axes groups cap nteams sa.dim width)
    (position : A.next≤ sa.cube.header.header) (endFit : sa.endAddress w u v k<2^w)
    (teamsFit : nteams<2^w) (widthFit : width≤w)
    (useBit : ∀ i,(uses i).bit=words.localUse (pathEdges slot a) (fun _ port => x port.val) i.1 i.2.1 i.2.2)
    (siteID : ∀ c (v : {v : N.Site // cell v=c}) g,(((cells c).observed v).filterMap Prod.snd).count g.val=
      (counters (tags v.val (pathEdges slot a v.val) (fun port => x port.val))).2 g)
    (source : UseOccurrence cs ≃ {i // routedPowerOwner tags words label team a i=t})
    (align : ∀ a', let i := (source a').val
      occurrencePair cs a'=(i.2.1.val,if (uses i).bit then 2^i.2.2.val else 0))
    (fields : ∀ c,(cells c).directory.reportedCounts=countFields ((reports c).privateWires+(reports c).supplied)
      gadgets (layout).countWidth)
    (digits : ∀ c g j,(reports c).counts g j=(cells c).bank
      ((reports c).privateWires+(reports c).supplied+g.val*(layout).countWidth+j.val))
    (bounded : ∀ c,rows t c<2^w) :
    let state := cellBank pub mac V.arguments.val.2.1 V.arguments.val.2.2
    ∃ receipt : FinishInput t rows width pub mac state V.arguments.val.2.2 p.tallyWords,
      receipt.post=sa.after ∧ receipt.raw=raw ∧
      receipt.operands=receiptOperands tags tablePosition words label team a t ordering reports sa.after cursor
        (pub 0).val (sa.cube.stop+1) ∧
      (∀ k < sa.after.start, k ≠ (pub 0).val+35 → receipt.selected k=V.arguments.val.2.2 k) ∧
      traceCost receipt.earlier ≤ selectedOperandsTicks (X).frame.count (X).frame.width := by
  intro state
  let assigned := cellsOfTape (rc.cells t) ((reportReturnEquiv seed mac V.controls.val.2.1).symm V.reports)
  have current : cs=assigned := by
    apply Eq.trans (rc.teamReports_withTape label team a tags words hosts stream (fun _ => 0) t)
    change cellsOfTape (rc.cells t) (tapes t)=_
    rw [tape]
  have allocation : ReportAllocation sa.before sa.after banks layout assigned cursor := alloc.tape _ _
  obtain ⟨selection,supplied,count⟩ := prepared_operands_on_visits sa t.val offsets ctl live ports (Fin.val ∘ team) D data
    V seed alloc deck H openPlace openReady rfl bankStart bankCount bankStride rfl wpos reportDim reportWidth marks
    sortedLo sortedHi ctlLo ctlHi place fit pointer controls nc nr cc endFit placed geom extra production
  change DiagonalTallyMaterialize.supplied _ (cellEnd assigned cursor) (cursor).descriptors (cellOperands assigned cursor) at supplied
  change (_ : Word w).val=(cellOperands assigned cursor).length at count
  rw [← current] at allocation supplied count
  exact preparedFinish sa pub control fieldWidth bodyCap slot tags x id words label team a t order uses cells packets reports A p
    mac state V.arguments.val.2.2 allocation bankStart bankCount bankStride frame parsed selection supplied count codes vertexCap
    digitsFit headerSize position endFit teamsFit widthFit wpos useBit siteID source align fields digits bounded

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedFinishFromReads.lean
section

/-! # The measured native finish for a complete recovered operand table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyRAM DiagonalTallyAllocation
open DiagonalTallyMaterialize DiagonalTallyCellReports RoutingISA DiagonalResidueRAM
open TeamContraction.ProcessorSlots TeamContraction.JointHeader TeamContraction.JointHeader.PositiveFields
open RoutingISA.SignedTaskArena RoutingISA.Evaluator FiniteEvaluator NativeAssignments
open scoped BigOperators Classical

variable {D B w : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    (sa : SignedTaskArena.Layout) (pub : Arg → Word w) (control fieldWidth bodyCap : ℕ)
set_option quotPrecheck false
set_option autoImplicit false
local_atom "layout" => reportLayout sa.before sa.after (Fin.val (pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop
local_atom "gadgets" => sa.p.report.gadgets
local_atom "nteams" => sa.cube.teams
variable {cell : N.Site → Fin sa.cube.cells}
    (slot : LiveBit N cell ↪ Slot sa.cube.n sa.cube.header.d sa.cube.header.blocks (sa.cube.h*sa.cube.b))
    (tags : N.Tables (Entry (Fin sa.p.parameters) (Fin sa.p.report.gadgets))) (x : Ports bits)
    (id : TableEntry sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s → Fin sa.p.report.gadgets)
    (words : PowerWords (Fin sa.cube.teams) (Fin sa.p.parameters) (Fin sa.p.report.gadgets) B N tags)
    (label : Fin sa.cube.cells → Label (sa.cube.n+1) sa.cube.header.d) (team : Fin sa.cube.header.d → Fin sa.cube.teams)
    (a : Path N cell sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.K sa.cube.s)
    (rc : ReceivedRows (fun _ : Fin sa.cube.teams => reportLayout sa.before sa.after (Fin.val (pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop) sa.cube.cells)
    (hosts : ∀ j : (u : Fin sa.cube.teams) × Fin (rc.cells u).length, pathCellOwner label team a (rc.order j)=j.1)
    (t : Fin sa.cube.teams) (tapes : ∀ u : Fin sa.cube.teams, ReportTape (rc.cells u))
    (packets : Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks × Vertex (sa.cube.n+1) → PacketRead)

local_atom "stream" => fun (u : Fin nteams) (j : ℕ) => if h : j<(reportBits (rc.cells u)).length then tapes u ⟨j,h⟩ else false
local_atom "reports" => rc.reportedWithTape stream (fun _ => 0)
local_atom "order" => rc.ledgerOrder tags words label team a hosts t
local_atom "ordering" => Orders.withNativeVertices tags words label team a t order
local_atom "tablePosition" => fun (_ : Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks) => id
local_atom "rows" => physicalRow slot tags x tablePosition words label team a
local_atom "cs" => teamReports tags words label team a t ordering reports
local_atom "cursor" => sa.after.reportCursor
local_atom "data" => pathBanks a sa.cube.header.packetBase sa.cube.singleBank
local_atom "X" => gadgetLookup sa pub (Fin.val ∘ team) t.val D data

variable {reserve axes groups cap width : ℕ} (A : StartupArena)
    (p : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width)
local_atom "raw" => rawAddress A reserve axes groups cap

include packets

set_option synthInstance.maxSize 4000
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

/-- Interpret the selected team's recovered original operand readers in the
actual signed program. The resulting receipt contains the protected memory,
the individual operand lookup events and their true transition bound. -/
theorem receivedFinishFromReads {banks : CellBanks.Layout} (mac : TeamOpcode.Macros w 8) {s : Bank w} {m : Memory w}
    (V : SignedPrep.Visits sa.id pub mac s m) {description : ℕ}
    (seed : PreparedReportInput pub V.controls.val.2.2 (rc.cells t) cursor description)
    (tape : tapes t=(reportReturnEquiv seed mac V.controls.val.2.1).symm V.reports)
    (alloc : ReportAllocation sa.before sa.after banks layout (rc.cells t) cursor)
    (bankStart : banks.bankStart=sa.cube.cellBank) (bankCount : banks.cells=sa.cube.cells)
    (bankStride : banks.stride=sa.cube.cellStride) (frame : (pub 0).val=A.frame)
    (parsed : HeaderSeed sa p pub raw t.val V.arguments.val.2.2)
    (deck : CubePacket.WordPrepared X sa.id pub V.owned.val.2.2)
    (H : OpenSuffix.Inputs) (openPlace : OpenSuffix.Placement H sa.cube sa.before (pub 0).val (readings V.owned.val.2.2))
    (openReady : OpenSuffix.Ready H (pub 0).val (readings V.owned.val.2.2) w)
    (wpos : 0<w) (reportDim : sa.dim≤2^w) (reportWidth : (layout).countWidth≤w)
    (marks : ∀ c∈rc.cells t, ∀ b∈c.bundles, ∀ g∈b.positions, g.parameter<2^w ∧ g.place<w)
    (offsets ctl live ports : ℕ)
    (sortedLo : (pub 0).val+112≤ sa.p.sorted) (sortedHi : sa.p.sorted+sa.p.padded≤ sa.cube.header.packetBase)
    (ctlLo : (pub 0).val+112≤ctl) (ctlHi : ctl+37≤ sa.cube.header.packetBase)
    {u v k : ℕ} (place : sa.SparsePlacement (pub 0).val ctl)
    (fit : (FragmentRows.Layout.fromFrame (pub 0).val (readings V.reports.val.2.2)).Fits w (readings V.reports.val.2.2))
    (pointer : readings V.reports.val.2.2 ((pub 0).val+92)=ctl)
    (controls : ∀ j : Fin 37, readings V.reports.val.2.2 (ctl+j.val)=sa.controls j.val)
    (nc : (FragmentRows.Layout.fromFrame (pub 0).val (readings V.reports.val.2.2)).host.count=sa.cube.cables)
    (nr : readings V.reports.val.2.2 ((pub 0).val+9)≤ sa.cube.maxRows) (cc : readings V.reports.val.2.2 ((pub 0).val+11)=sa.cube.cells)
    {Orig : Type} (placed : ℕ → CellPacket.Placed Orig) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (production : let parts := (ScheduleClock.argumentVisitsEquiv pub mac V.reports.val.2.1 V.reports.val.2.2).symm V.arguments
      ∃ src : ScheduleClock.SparseCallInput pub parts.2.1.val.2.2, ScheduleClock.ProducedRoster sa
        (sa.controlRows t.val (pub 0).val offsets ctl live ports) (readings parts.1.val.2.2) placed geom extra src)
    (codes : ∀ e,sa.id e=(id e).val)
    (vertexCap : (X).frame.count≤ sa.p.report.vertices)
    (digitsFit : Tally.argumentWidth sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s≤ sa.p.report.cubeWidth)
    (headerSize : A.header=PositiveFields.width reserve axes groups cap nteams sa.dim width)
    (position : A.next≤ sa.cube.header.header) (endFit : sa.endAddress w u v k<2^w)
    (teamsFit : nteams<2^w) (widthFit : width≤w)
    (reads : ReportReaders slot tags x words label team a t ordering reports)
    (bounded : ∀ c,rows t c<2^w) :
    let state := cellBank pub mac V.arguments.val.2.1 V.arguments.val.2.2
    ∃ receipt : FinishInput t rows width pub mac state V.arguments.val.2.2 p.tallyWords,
      receipt.post=sa.after ∧ receipt.raw=raw ∧
      receipt.operands=receiptOperands tags tablePosition words label team a t ordering reports sa.after cursor
        (pub 0).val (sa.cube.stop+1) ∧
      (∀ k < sa.after.start, k ≠ (pub 0).val+35 → receipt.selected k=V.arguments.val.2.2 k) ∧
      traceCost receipt.earlier ≤ selectedOperandsTicks (X).frame.count (X).frame.width :=
  receivedFinish sa pub control fieldWidth bodyCap slot tags x id words label team a rc hosts t tapes reads.use
    reads.cells packets A p mac V seed tape alloc bankStart bankCount bankStride frame parsed deck H openPlace openReady
    wpos reportDim reportWidth marks offsets ctl live ports sortedLo sortedHi ctlLo ctlHi place fit pointer controls
    nc nr cc placed geom extra production codes vertexCap digitsFit headerSize position endFit teamsFit widthFit
    reads.useBit reads.siteID reads.source reads.align reads.fields reads.digits bounded

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReceivedReportLayoutCast.lean
section

/-! # Rewriting the installed processor frame in a physical report ledger -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open Crossing Diagonal.CellEntries DiagonalTallyCellReports DiagonalTallyMaterialize DiagonalTallyAllocation
open RoutingISA RoutingISA.SignedTaskArena

variable {T C : ℕ} {l l' : ReportLayout} (R : ReceivedRows (fun _ : Fin T => l) C)

/-- Use the same physical roster after identifying its common report layout. -/
def atLayout (h : l=l') : ReceivedRows (fun _ : Fin T => l') C := h ▸ R

/-- Reindex the genuine finite report tapes together with their roster. -/
def tapesAtLayout (h : l=l') (tapes : ∀ t,ReportTape (R.cells t)) :
    ∀ t,ReportTape ((R.atLayout h).cells t) := by
  cases h
  exact tapes

/-- Transport the processor ownership of every physical roster ordinal. -/
theorem ownersAtLayout (h : l=l') (owner : Fin C → Fin T)
    (own : ∀ j : (t : Fin T) × Fin (R.cells t).length,owner (R.order j)=j.1)
    (j : (t : Fin T) × Fin ((R.atLayout h).cells t).length) : owner ((R.atLayout h).order j)=j.1 := by
  cases h
  exact own j

section Frame
open NativeLedger
variable {D B : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    (sa : SignedTaskArena.Layout) {cell : N.Site → Fin sa.cube.cells} (control fieldWidth bodyCap : ℕ)
    {before after : ℕ}
local notation3 (prettyPrint := false) "chart" j =>
  reportLayout sa.before sa.after j control sa.p.parameters fieldWidth bodyCap sa.cube.stop
variable (rc : ReceivedRows (fun _ : Fin sa.cube.teams =>
      reportLayout sa.before sa.after before control sa.p.parameters fieldWidth bodyCap sa.cube.stop) sa.cube.cells) (frame : before=after)
    (slot : LiveBit N cell ↪ Slot sa.cube.n sa.cube.header.d sa.cube.header.blocks (sa.cube.h*sa.cube.b))
    (tags : N.Tables (Entry (Fin sa.p.parameters) (Fin sa.p.report.gadgets))) (x : Ports bits)
    (words : PowerWords (Fin sa.cube.teams) (Fin sa.p.parameters) (Fin sa.p.report.gadgets) B N tags)
    (label : Fin sa.cube.cells → Label (sa.cube.n+1) sa.cube.header.d)
    (owner : Fin sa.cube.header.d → Fin sa.cube.teams)
    (a : Path N cell sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.K sa.cube.s)
    (hosts : ∀ j : (u : Fin sa.cube.teams) × Fin (rc.cells u).length, pathCellOwner label owner a (rc.order j)=j.1)
    (t : Fin sa.cube.teams) (src : ∀ u,ReportAssignments (rc.cells u))
local_atom "eqL" => congrArg (fun j => chart j) frame
local_atom "inputs" =>
  rc.tapesAtLayout (l' := chart after) eqL (fun u => (reportAssignmentEquiv (rc.cells u)).symm (src u))
local_atom "roster" => rc.atLayout (l' := chart after) eqL
local_atom "stream" => fun u j =>
  if h : j<(reportBits ((roster).cells u)).length then inputs u ⟨j,h⟩ else false
local notation3 (prettyPrint := false) "ord(" rr "," own ")" =>
  Orders.withNativeVertices tags words label owner a t ((rr).ledgerOrder tags words label owner a own t)

/-- The finite digits and both sets of counting identities persist when the
installed frame is rewritten to the public operand of a given prefix. -/
def readersAtFrame (reads : ReportReaders (l := chart before) slot tags x words label owner a t (ord(rc,hosts))
    (rc.reportedWithTape (rc.sourceReportStream src) (fun _ => 0))) :
    ReportReaders (l := chart after) slot tags x words label owner a t (ord(roster,rc.ownersAtLayout eqL _ hosts))
      ((roster).reportedWithTape stream (fun _ => 0)) :=
  match frame with
  | rfl => reads

end Frame
end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReceivedFrameAllocation.lean
section

/-! # The physical cell allocation after reading the installed frame register -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace Cube.Physical.NativeAssignments.ReceivedRows

open DiagonalTallyCellReports DiagonalTallyAllocation RoutingISA RoutingISA.SignedTaskArena

variable (sa : SignedTaskArena.Layout) (control fieldWidth bodyCap : ℕ) {before after : ℕ}
local notation3 (prettyPrint := false) "chart" j =>
  reportLayout sa.before sa.after j control sa.p.parameters fieldWidth bodyCap sa.cube.stop

/-- Changing the spelling of the frame in both the public cell writer and the
report chart preserves the selected allocation with its original cursor. -/
theorem allocationAtFrame (rc : ReceivedRows (fun _ : Fin sa.cube.teams => chart before) sa.cube.cells)
    (installed : before=after) (t : Fin sa.cube.teams)
    (bankControl : ℕ) (axis : Fin (sa.cube.n+1)) {cursor : ReportCursor}
    (allocation : ReportAllocation sa.before sa.after (sa.cube.cellWriter before bankControl axis)
      (chart before) (rc.cells t) cursor) :
    ReportAllocation sa.before sa.after (sa.cube.cellWriter after bankControl axis)
      (chart after) ((rc.atLayout (l' := chart after) (congrArg (fun j => chart j) installed)).cells t) cursor :=
  match installed with
  | rfl => allocation

/-- The reindexed physical roster contains the same marked parameters and
binary places as the installed source rows. -/
theorem marksAtFrame (rc : ReceivedRows (fun _ : Fin sa.cube.teams => chart before) sa.cube.cells)
    (installed : before=after) (t : Fin sa.cube.teams) {w : ℕ}
    (marks : ∀ c ∈ rc.cells t, ∀ b ∈ c.bundles, ∀ g ∈ b.positions, g.parameter < 2^w ∧ g.place < w) :
    ∀ c ∈ (rc.atLayout (l' := chart after) (congrArg (fun j => chart j) installed)).cells t,
      ∀ b ∈ c.bundles, ∀ g ∈ b.positions, g.parameter < 2^w ∧ g.place < w :=
  match installed with
  | rfl => marks

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPrefixFinishRun.lean
section

/-! # The checked finish of an actual returning positive prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyRAM DiagonalTallyAllocation
open DiagonalTallyMaterialize DiagonalTallyCellReports RoutingISA DiagonalResidueRAM
open TeamContraction.ProcessorSlots TeamContraction.JointHeader TeamContraction.JointHeader.PositiveFields
open RoutingISA.SignedTaskArena RoutingISA.Evaluator FiniteEvaluator NativeAssignments
open scoped BigOperators Classical

open CompactMachine CellMacro.Generator

section Prefix
variable {n d b h K s w : ℕ} {id : TableEntry d b h K s → ℕ} {gen : Fragment IO}
  (S : PositiveTeam id gen n w) (pr : S.Prefix)

/-- Split the real preparation return of this prefix into its seven native visits. -/
noncomputable abbrev prefixVisits :=
  (SignedPrep.visitsEquiv id S.pub (install gen n S.routines) (S.pins pr.1).val.2.1 (S.pins pr.1).val.2.2).symm
    pr.2

/-- The argument materialization returns on precisely the register bank and RAM
recorded by the original positive preparation. -/
theorem prefixVisits_state : (prefixVisits S pr).arguments.val.2 = pr.2.val.2 := by
  let split := SignedPrep.visitsEquiv id S.pub (install gen n S.routines) (S.pins pr.1).val.2.1 (S.pins pr.1).val.2.2
  exact (SignedPrep.visitsEquiv_outState id S.pub _ (prefixVisits S pr)).symm.trans
    (congrArg (fun p => p.val.2) (split.apply_symm_apply pr.2))

end Prefix

variable {D B w : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    (sa : SignedTaskArena.Layout) {gen : Fragment IO} {n : ℕ} (S : PositiveTeam sa.id gen n w) (pr : S.Prefix) (control fieldWidth bodyCap : ℕ)
set_option quotPrecheck false
set_option autoImplicit false
local_atom "pub" => S.pub
local_atom "mac" => install gen n S.routines
local_atom "visited" => prefixVisits S pr
local_atom "reportL" => reportLayout sa.before sa.after (Fin.val (S.pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop
local_atom "gadgets" => sa.p.report.gadgets
local_atom "nteams" => sa.cube.teams
variable {cell : N.Site → Fin sa.cube.cells}
    (slot : LiveBit N cell ↪ Slot sa.cube.n sa.cube.header.d sa.cube.header.blocks (sa.cube.h*sa.cube.b))
    (tags : N.Tables (Entry (Fin sa.p.parameters) (Fin sa.p.report.gadgets))) (x : Ports bits)
    (id : TableEntry sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s → Fin sa.p.report.gadgets)
    (words : PowerWords (Fin sa.cube.teams) (Fin sa.p.parameters) (Fin sa.p.report.gadgets) B N tags)
    (label : Fin sa.cube.cells → Label (sa.cube.n+1) sa.cube.header.d) (team : Fin sa.cube.header.d → Fin sa.cube.teams)
    (a : Path N cell sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.K sa.cube.s)
    (rc : ReceivedRows (fun _ : Fin sa.cube.teams => reportLayout sa.before sa.after (Fin.val (S.pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop) sa.cube.cells)
    (hosts : ∀ j : (u : Fin sa.cube.teams) × Fin (rc.cells u).length, pathCellOwner label team a (rc.order j)=j.1)
    (t : Fin sa.cube.teams) (tapes : ∀ u : Fin sa.cube.teams, ReportTape (rc.cells u))

local_atom "stream" => fun (u : Fin nteams) (j : ℕ) => if h : j<(reportBits (rc.cells u)).length then tapes u ⟨j,h⟩ else false
local_atom "reports" => rc.reportedWithTape stream (fun _ => 0)
local_atom "order" => rc.ledgerOrder tags words label team a hosts t
local_atom "ordering" => Orders.withNativeVertices tags words label team a t order
local_atom "tablePosition" => fun (_ : Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks) => id
local_atom "rows" => physicalRow slot tags x tablePosition words label team a
local_atom "cs" => teamReports tags words label team a t ordering reports
local_atom "cursor" => sa.after.reportCursor
local_atom "data" => pathBanks a sa.cube.header.packetBase sa.cube.singleBank
local_atom "X" => gadgetLookup sa pub (Fin.val ∘ team) t.val D data

variable {reserve axes groups cap width : ℕ} (A : StartupArena)
    (p : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width)
local_atom "raw" => rawAddress A reserve axes groups cap


set_option synthInstance.maxSize 4000
set_option maxRecDepth 14000
set_option maxHeartbeats 2200000

/-- The observed report, sparse argument and allocation facts at one *existing*
positive prefix. The visit is reconstructed from that prefix, so its final
memory cannot be chosen independently of the later receipt. -/
structure PrefixFinishRun where
  /-- The installed layout of the receiving cell banks. -/
  banks : CellBanks.Layout
  /-- Length of the source description in the report scanner. -/
  description : ℕ
  seed : PreparedReportInput pub (visited).controls.val.2.2 (rc.cells t) cursor description
  chosenTape : tapes t=(reportReturnEquiv seed mac (visited).controls.val.2.1).symm (visited).reports
  alloc : ReportAllocation sa.before sa.after banks reportL (rc.cells t) cursor
  bankStart : banks.bankStart=sa.cube.cellBank
  bankCount : banks.cells=sa.cube.cells
  bankStride : banks.stride=sa.cube.cellStride
  frame : (pub 0).val=A.frame
  parsed : HeaderSeed sa p pub raw t.val (visited).arguments.val.2.2
  deck : CubePacket.WordPrepared X sa.id pub (visited).owned.val.2.2
  /-- The directed row assignments and field pointers passed to the open suffix. -/
  inputs : OpenSuffix.Inputs
  openPlace : OpenSuffix.Placement inputs sa.cube sa.before (pub 0).val (readings (visited).owned.val.2.2)
  openReady : OpenSuffix.Ready inputs (pub 0).val (readings (visited).owned.val.2.2) w
  wordPos : 0<w
  reportDim : sa.dim≤2^w
  reportWidth : (reportL).countWidth≤w
  marks : ∀ c∈rc.cells t, ∀ b∈c.bundles, ∀ g∈b.positions, g.parameter<2^w ∧ g.place<w
  /-- Base of the source endpoint-offset table. -/
  offsets : ℕ
  /-- First address of the array of 37 signed controls. -/
  ctl : ℕ
  /-- Address of the first live-pair entry. -/
  live : ℕ
  /-- Number of public port entries. -/
  ports : ℕ
  sortedLo : (pub 0).val+112≤ sa.p.sorted
  sortedHi : sa.p.sorted+sa.p.padded≤ sa.cube.header.packetBase
  ctlLo : (pub 0).val+112≤ ctl
  ctlHi : ctl+37≤ sa.cube.header.packetBase
  /-- Number of private geometry sorting inputs reserved by the arena. -/
  sortInputs : ℕ
  /-- Gate budget used by the geometry sorter in the arena extent. -/
  sortGates : ℕ
  /-- Gate budget of the selected finite-field reader. -/
  readerGates : ℕ
  place : sa.SparsePlacement (pub 0).val ctl
  fit : (FragmentRows.Layout.fromFrame (pub 0).val (readings (visited).reports.val.2.2)).Fits w (readings (visited).reports.val.2.2)
  pointer : readings (visited).reports.val.2.2 ((pub 0).val+92)=ctl
  controls : ∀ j : Fin 37, readings (visited).reports.val.2.2 (ctl+j.val)=sa.controls j.val
  cables : (FragmentRows.Layout.fromFrame (pub 0).val (readings (visited).reports.val.2.2)).host.count=sa.cube.cables
  rowsFit : readings (visited).reports.val.2.2 ((pub 0).val+9)≤ sa.cube.maxRows
  cells : readings (visited).reports.val.2.2 ((pub 0).val+11)=sa.cube.cells
  /-- The physical type of original sites referenced by sparse cells. -/
  Orig : Type
  /-- The placed original-site lists indexed by their physical cells. -/
  placed : ℕ → CellPacket.Placed Orig
  /-- The geometry words seen by the sparse launcher. -/
  geom : ℕ → ℕ
  /-- Supplemental records issued for each physical cell. -/
  extra : ℕ → List CellSparse.Record
  production : let parts := (ScheduleClock.argumentVisitsEquiv pub mac (visited).reports.val.2.1 (visited).reports.val.2.2).symm (visited).arguments
    ∃ src : ScheduleClock.SparseCallInput pub parts.2.1.val.2.2, ScheduleClock.ProducedRoster sa
      (sa.controlRows t.val (pub 0).val offsets ctl live ports) (readings parts.1.val.2.2) placed geom extra src
  codes : ∀ e,sa.id e=(id e).val
  vertexCap : (X).frame.count≤ sa.p.report.vertices
  digitsFit : Tally.argumentWidth sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s≤ sa.p.report.cubeWidth
  headerSize : A.header=PositiveFields.width reserve axes groups cap nteams sa.dim width
  position : A.next≤ sa.cube.header.header
  endFit : sa.endAddress w sortInputs sortGates readerGates<2^w
  teamsFit : nteams<2^w
  widthFit : width≤w

set_option maxHeartbeats 185000 in
/-- The private calls, selected packet-ID scan, and unary tally reads finish
on the *same* raw path returned by this positive preparation. Low reader
addresses are preserved except for the actual selected-operand count. The cost
is that of the selected-ID scan on this path's true directory. -/
theorem PrefixFinishRun.targetReceipt
    (run : PrefixFinishRun sa S pr control fieldWidth bodyCap id team a rc t tapes A p)
    (reads : ReportReaders slot tags x words label team a t ordering reports)
    (sourceRows : Fin sa.cube.teams → Fin sa.dim → ℕ) (numbered : rows = sourceRows)
    (bounded : ∀ c,sourceRows t c < 2^w) :
    ∃ receipt : FinishInput t sourceRows width pub mac
        (cellBank pub mac pr.2.val.2.1 pr.2.val.2.2) pr.2.val.2.2 p.tallyWords,
      receipt.post=sa.after ∧ receipt.raw=raw ∧
      receipt.operands=receiptOperands tags tablePosition words label team a t ordering reports sa.after cursor
        (pub 0).val (sa.cube.stop+1) ∧
      (∀ k < sa.after.start, k ≠ (pub 0).val+35 → receipt.selected k=pr.2.val.2.2 k) ∧
      traceCost receipt.earlier ≤ selectedOperandsTicks (X).frame.count (X).frame.width ∧
      (pub 0).val=A.frame ∧ A.next ≤ sa.cube.header.header := by
  subst sourceRows
  let packets (v : Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks × Vertex (sa.cube.n+1)) :
      PacketRead :=
    let u := pathOwner label team a (.inr v)
    let i := (nativeVertexOrder label team a u).symm ⟨v,rfl⟩
    ⟨sa.after.ids+i.val,sa.cube.stop,(pub 0).val+82,sa.cube.stop+1⟩
  let result (st : Bank w × Memory w) := ∃ receipt : FinishInput t rows width pub mac
      (cellBank pub mac st.1 st.2) st.2 p.tallyWords,
    receipt.post=sa.after ∧ receipt.raw=raw ∧
    receipt.operands=receiptOperands tags tablePosition words label team a t ordering reports sa.after cursor
      (pub 0).val (sa.cube.stop+1) ∧
    (∀ k < sa.after.start, k ≠ (pub 0).val+35 → receipt.selected k=st.2 k) ∧
    traceCost receipt.earlier ≤ selectedOperandsTicks (X).frame.count (X).frame.width ∧
    (pub 0).val=A.frame ∧ A.next ≤ sa.cube.header.header
  apply (congrArg result (prefixVisits_state S pr)).mp
  obtain ⟨receipt,post,rawEq,operands,kept,clock⟩ :=
    receivedFinishFromReads sa pub control fieldWidth bodyCap slot tags x id words label team a rc hosts
      t tapes packets A p mac visited run.seed run.chosenTape run.alloc run.bankStart run.bankCount
      run.bankStride run.frame run.parsed run.deck run.inputs run.openPlace run.openReady run.wordPos
      run.reportDim run.reportWidth run.marks run.offsets run.ctl run.live run.ports run.sortedLo
      run.sortedHi run.ctlLo run.ctlHi run.place run.fit run.pointer run.controls run.cables run.rowsFit
      run.cells run.placed run.geom run.extra run.production run.codes run.vertexCap run.digitsFit
      run.headerSize run.position run.endFit run.teamsFit run.widthFit reads bounded
  exact ⟨receipt,post,rawEq,operands,kept,clock,run.frame,run.position⟩

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReportCutLayoutCast.lean
section

/-! # Restoring original report assignments at the actual processor frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open VPVNP.BurstRAM DiagonalTallyCellReports DiagonalTallyAllocation RoutingISA
open RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep

variable {T C : ℕ} {l l' : ReportLayout} (R : ReceivedRows (fun _ : Fin T => l) C)

/-- Carry the same finite assignment at every physical cell across the
equality identifying the common chart and the installed processor frame. -/
def assignmentsAtLayout (h : l=l') (src : ∀ u, ReportAssignments (R.cells u)) :
    ∀ u, ReportAssignments ((R.atLayout h).cells u) := by
  cases h
  exact src

/-- Encoding commutes with changing the chart by the actual frame equality. -/
theorem tapesAtLayout_assignments (h : l=l') (src : ∀ u, ReportAssignments (R.cells u)) :
    R.tapesAtLayout h (fun u => (reportAssignmentEquiv (R.cells u)).symm (src u)) =
      fun u => (reportAssignmentEquiv ((R.atLayout h).cells u)).symm (R.assignmentsAtLayout h src u) := by
  cases h
  rfl

/-- The same report scanner return has the same fitted sparse continuation
when reindexed to the actual physical frame. -/
def cutAtLayout (h : l=l') (src : ∀ u, ReportAssignments (R.cells u)) (t : Fin T)
    {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    (actual : Returns prepareCellReports pub mac s m) {cur : ReportCursor} {desc : ℕ}
    (cut : ReportArgumentCut actual (src t) cur desc) :
    ReportArgumentCut actual (R.assignmentsAtLayout h src t) cur desc := by
  cases h
  exact cut

/-- All installed addresses and capacity bounds belong to the same received
list after identifying the two physically equal report layouts. -/
theorem allocationAtLayout (h : l=l') (t : Fin T) {pre : BeforeTasks} {post : AfterTasks}
    {banks : CellBanks.Layout} {cur : ReportCursor}
    (alloc : ReportAllocation pre post banks l (R.cells t) cur) :
    ReportAllocation pre post banks l' ((R.atLayout h).cells t) cur := by
  cases h
  exact alloc

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExactCandidateReportCut.lean
section

/-! # A report proposal on the concrete common chart of a returned team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open VPVNP.BurstRAM DiagonalTallyCellReports RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep

variable {T C : ℕ} {charts : Fin T → ReportLayout} (R : ReceivedRows charts C)
    {l l' : ReportLayout}

/-- Regard the actual returned directory as a directory on the selected
common report layout. -/
def onCommonChart (common : charts=fun _ => l) : ReceivedRows (fun _ : Fin T => l) C := common ▸ R

/-- The original source assignment on each returned team after recognizing
its common report layout. -/
def onCommonProposal (common : charts=fun _ => l) (src : ∀ u, ReportAssignments (R.cells u)) :
    ∀ u, ReportAssignments ((R.onCommonChart common).cells u) := by
  subst charts
  exact src

/-- Both the chosen layout and the native frame equality preserve the tape
and the sparse continuation on the particular original report return. -/
theorem exactSourceCut (common : charts=fun _ => l) (localFrame : l=l')
    (src : ∀ u, ReportAssignments (R.cells u)) (u : Fin T) {w : ℕ} {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w} (actual : Returns prepareCellReports pub mac s m)
    {cur : ReportCursor} {desc : ℕ} (read : ReportArgumentCut actual (src u) cur desc) :
    Nonempty (ReportArgumentCut actual
      ((R.onCommonChart common).assignmentsAtLayout localFrame (R.onCommonProposal common src) u) cur desc) := by
  subst charts
  exact ⟨R.cutAtLayout localFrame src u actual read⟩

/-- Transport the proposal along an equality of physical frame families,
keeping the observed native return fixed, then identify the public frame
on which its original selected team actually runs. -/
theorem sourceCutOnFrames {Frames : Type*} {shape : Frames → Fin T → ReportLayout}
    (directory : (fs : Frames) → ReceivedRows (shape fs) C) {physical uniform : Frames}
    (alignment : physical=uniform) (common : shape uniform=fun _ => l) (active : l=l')
    (src : ∀ u, ReportAssignments ((directory physical).cells u)) (u : Fin T) {w : ℕ} {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w} (actual : Returns prepareCellReports pub mac s m)
    {cur : ReportCursor} {description : ℕ} (cut : ReportArgumentCut actual (src u) cur description) :
    let rr := directory uniform
    let proposed := cast (congrArg (fun fs => (t : Fin T) → ReportAssignments ((directory fs).cells t)) alignment) src
    Nonempty (ReportArgumentCut actual
      ((rr.onCommonChart common).assignmentsAtLayout active (rr.onCommonProposal common proposed) u) cur description) := by
  subst uniform
  exact (directory physical).exactSourceCut common active src u actual cut

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenReceivedAllocation.lean
section

/-! # Allocating the frozen signed report cells at the actual prefix frame -/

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
set_option maxHeartbeats 3200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m} {S : SiteSchedule e}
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
    {ns ne np : ℕ}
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
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local_atom "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local_atom "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
variable (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
local_atom "code" => (ParseTable.numberedLabelEquiv ord k s).toEmbedding.trans Fin.valEmbedding
local_atom "baseProg" => Boundary.wiredSeedStatePrograms S W position code sites edges ports copies table words
local_atom "source" => EnrichedTape.base (Gadget := Gadget) p fit W position leaf rfl
local_atom "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local_atom "M" => (C).machine
local_atom "rows" => (C).privateSiteRows key seeds
local_atom "oldPorts" => privatePorts S key
local_atom "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
local_atom "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local_atom "net" => EnrichedTape.network (pins := pins) p fit position free count M leaf rfl q
local_atom "host" => ((Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2))).symm.toEmbedding.trans
  (enrichedOuterHosts M leaf q).site)
local_atom "lastProgs" => (C).machine.terminalPrivatePrograms rows (num ∘ pos) leaf baseProg q
local_atom "programs" => enrichedSewnPrograms G₁ axes d order position count M leaf rfl (Flat.portRows T (oldPorts T))
  hp q lastProgs
local_atom "slabs" => fun j : Fin ((fan S)^T) × (Fin axes → Deck (d+2)) => W.seedSlab position code sites edges ports j.2
local_atom "hidden" => W.bottomChoicesEquiv position edges slabs (fun _ => rfl)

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

local_atom "deliveries" => freeDirectory R r ((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))
  link tiles seedBlock ((fan S)^T*tiles) desc
variable {extra exponent dlog Q A B₀ tick : ℕ} {sc : EpochScales S (cube.pred+1) extra}
    (sched : JointSchedule.{0} sc (exponent+1) dlog Q A B₀ tick) (initial : ProcessorSlots.StartupArena)
    (H reserve ceiling outputs field : ℕ) (dirs : SignedTaskArena.GeometryDirectories)
local_atom "fullTask" => sched.frozenSignedTask cube (k+1) k s H initial deliveries reserve ceiling outputs field dirs
local_atom "parameters" => (fullTask).p
local_atom "gap" => (fullTask).p.privateGap
local_atom "arenaBase" =>
  GeometryAdvice.Allocation.stop (initial.next+7*(deliveries).candidates) reserve ceiling outputs field (sched.physical.word (k+1))
local_atom "profileBits" => reserve
local_atom "cell" => fun v : (net).Site => number (reduceMove (depth S (d+1) T) ((lastState).route.origin v))
local_atom "edge" => FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp (lastState).rows.edge
local_atom "port" => (finProdFinEquiv.toEmbedding : FreeBlock R tiles ↪ Fin ((R+1)*tiles))
local_atom "original" => originalDescriptionRows M leaf q deliveries rfl order
local_atom "live" => (Equiv.refl (FreeBlock R tiles)).toEmbedding
local_atom "packed" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap q
local_atom "allRows" => calibrated G₀ lit order position W code sites edges ports table words good
local_atom "rowBudget" => (allRows).choose_spec q number edge port gap
local_atom "demandRows" => RoutingOutputs.NativeDemands.rows net cell edge port deliveries original live gap
local_atom "recv" => RoutingOutputs.NativeDemands.receiver net cell edge port deliveries original live gap (allRows).choose
local_atom "weight" => fun z : Fin (demandRows).length => (demandRows)[z.val].width

local_atom "B" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap

local_atom "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local_atom "task" => (SignedTaskArena.Layout.mk arena (cube.cubeID e) parameters)
local_atom "frame" => fun _ : Fin (R+1) => initial.frame
local_atom "origin" => fun _ : Fin (R+1) =>
  GeometryAdvice.Allocation.dest (initial.next+7*(deliveries).candidates) reserve ceiling outputs field
local_atom "charts" => fun u : Fin (R+1) =>
  reportLayout (task).before (task).after (frame u)
    (RoutingOutputs.controlsBase (origin u) (arena).cables cells (deliveries).entries ((R+1)*tiles))
    (parameters).parameters (parameters).siteWidth (parameters).bodyCap (arena).stop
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

local_atom "core" => fun j : Fin (deliveries).entries =>
  W.seedCoreBundle position code sites edges ports ((bundleIdx j).2) (sourceSlot j) (boxStart j) copies
local_atom "received" => plan.signedReceivedRows p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin

open CellSparse
open Packing.InheritedBank Packing.BottomReports


local_atom "ctl" => RoutingOutputs.controlsBase ((origin) 0) (arena).cables
  cells (deliveries).entries ((R+1)*tiles)
local notation3 (prettyPrint := false) "report(" j ")" =>
  reportLayout (task).before (task).after j ctl (parameters).parameters (parameters).siteWidth
    (parameters).bodyCap (arena).stop

/-- Each selected source cell is allocated at its native receive-bank address,
with the exact header, report tags, unary uses, and finite row ordering required
by the positive suffix. The cut may use any actual public register with this
startup frame, and it retains the same original mark and bank bounds. -/
theorem signedReceivedRows_frozenAllocation {w : ℕ} (hm : 0 < m) (hr : 1≤r) (short : seedBlock≤link)
    (gpos : 0 < (parameters).report.gadgets) (fits : ∀ z, num (pos z) ≤ (parameters).report.gadgets-1)
    (length : r=stretch sched.ρ (k+1)) (indexDepth : CoverScale.initialDepth (Cube D) r (k+1)=d+1)
    (history : T=epochs sc.τ (k+1)) (teams : R=sched.physical.teamsPred (k+1))
    (labelFit : Branch.pairedTableParameters (k+1) s ≤ 2^w) (wordFit : logWidth r (k+1) ≤ w)
    (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (u : Fin (R+1)) (axis : Fin (cube.pred+1))
    (frameWord : ℕ) (installed : initial.frame=frameWord) {level limit : ℕ} :
    let size := S.publicProgramFactor^T*mass
    let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    let Z := signedMarkedLimit copies seedCap coeff size
    SignedReceivedScale level (TeamScales.width (k+1) (1/4)) (parameters).report.countWidth (parameters).report.gadgets size
      (max (tableLimit e) (max 8 seedCap)) Z limit →
    let rc := (received v).atLayout (congrArg (fun j => report(j)) installed)
    ReportAllocation (task).before (task).after ((arena).cellWriter frameWord ctl axis) (report(frameWord))
      (rc.cells u) (task).after.reportCursor ∧
    ∀ c ∈ rc.cells u, ∀ b ∈ c.bundles, ∀ g ∈ b.positions, g.parameter<2^w ∧ g.place<w := by
  intro size coeff Z scaleRoom rc
  have cEq : cells=CoverScale.sites (Cube D) (depth S (d+1) T) := by
    simpa only [CoverScale.sites,Fintype.card_fin] using (Fintype.card_congr number).symm
  have cellsFit : cells≤(parameters).report.cells := by
    change cells≤CoverScale.sites (Cube D) (depth S (CoverScale.initialDepth (Cube D) (stretch sched.ρ (k+1)) (k+1)) (epochs sc.τ (k+1)))
    rw [←length,indexDepth,←history,cEq]
  have bundlesFit : (deliveries).entries≤(parameters).report.bundles := by
    change (fan S)^T*tiles ≤ (epochCopies S)^(epochs sc.τ (k+1))*CoverScale.sites (Cube D) (CoverScale.initialDepth (Cube D) (stretch sched.ρ (k+1)) (k+1))
    rw [←length,indexDepth,←history,←seedPortCount (D:=D) d]; rfl
  have rooms := plan.signedReportBundle_frozen_room p fit W position code sites edges ports table words good seeds free
    count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits sched initial H reserve ceiling outputs
    field dirs length indexDepth history teams
  have receive := plan.signedReceivedRows_supply_stride p fit W position code sites edges ports table words good seeds free
    count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin hm hr short gpos fits v scaleRoom
  have reservation : ∀ c : Fin cells, supply c.val+
      ((parameters).report.gadgets*(parameters).report.countWidth+weightedCopies ((BundleDirectory.sourceRows home c.val).map bundle)) ≤
      (arena).cellStride := by
    intro c
    have widthEq := (FinalReports.bank_sizes net (B).cell (fun z => ((B).programs z).program) c).2.2
    apply (Nat.add_le_add_right widthEq.le _).trans
    exact receive c
  have beforeBank : initial.frame+96 ≤ (arena).cellBank := by
    apply le_trans _ (task).open_table_order.1
    change initial.frame+96 ≤ arenaBase
    dsimp only [GeometryAdvice.Allocation.stop,GeometryAdvice.Allocation.packed,GeometryAdvice.Allocation.dense,
      GeometryAdvice.Allocation.dest,GeometryAdvice.Allocation.temp,ProcessorSlots.StartupArena.next,
      ProcessorSlots.StartupArena.hbase,ProcessorSlots.StartupArena.ibase,ProcessorSlots.StartupArena.broadcastBase,
      ProcessorSlots.StartupArena.dense]
    omega
  have allocated := (task).sourceCellsAllocation (control:=ctl) home bundle
    (fun c => (B).owners v.1 ((packed).label c (BorderVNP.Cube.Physical.chosen cube.b cube.width v.1)))
    (routedOwnerWord arena (B).owners (packed).label v) (routedOwnerWord_at arena (B).owners (packed).label v)
    supply wire (fun _ _ _ => false) u axis beforeBank cellsFit bundlesFit reservation rooms.1 rooms.2.1 rooms.2.2.le
  exact ⟨(received v).allocationAtFrame task ctl (parameters).siteWidth (parameters).bodyCap installed u ctl axis allocated,
    (received v).marksAtFrame task ctl (parameters).siteWidth (parameters).bodyCap installed u
      (plan.signedReceivedRows_markRoom p fit W position sites edges ports table words good seeds free count pos num hp q
        cube α ξ calibrated lit hd number parameters ord arenaBase profileBits frame origin labelFit hr wordFit v u)⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReturnedPrefixAssembly.lean
section

/-! # Building a positive-prefix finish from its returned source reports -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyRAM DiagonalTallyAllocation
open DiagonalTallyMaterialize DiagonalTallyCellReports RoutingISA DiagonalResidueRAM
open TeamContraction.ProcessorSlots TeamContraction.JointHeader TeamContraction.JointHeader.PositiveFields
open RoutingISA.SignedTaskArena RoutingISA.Evaluator FiniteEvaluator NativeAssignments
open scoped BigOperators Classical

open CompactMachine CellMacro.Generator

variable {D w : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    (sa : SignedTaskArena.Layout) {gen : Fragment IO} {n : ℕ} (S : PositiveTeam sa.id gen n w) (pr : S.Prefix) (control fieldWidth bodyCap : ℕ)
set_option quotPrecheck false
set_option autoImplicit false
local_atom "pub" => S.pub
local_atom "mac" => install gen n S.routines
local_atom "visited" => prefixVisits S pr
local_atom "reportL" => reportLayout sa.before sa.after (Fin.val (S.pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop
local_atom "nteams" => sa.cube.teams
variable {cell : N.Site → Fin sa.cube.cells}
    (id : TableEntry sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s → Fin sa.p.report.gadgets)
    (team : Fin sa.cube.header.d → Fin sa.cube.teams)
    (a : Path N cell sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.K sa.cube.s)
    (rc : ReceivedRows (fun _ : Fin sa.cube.teams => reportLayout sa.before sa.after (Fin.val (S.pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop) sa.cube.cells)
    (t : Fin sa.cube.teams)

local_atom "cursor" => sa.after.reportCursor
local_atom "data" => pathBanks a sa.cube.header.packetBase sa.cube.singleBank
local_atom "X" => gadgetLookup sa pub (Fin.val ∘ team) t.val D data

variable {reserve axes groups cap width : ℕ} (A : StartupArena)
    (p : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width)
local_atom "raw" => rawAddress A reserve axes groups cap


set_option synthInstance.maxSize 4000
set_option maxRecDepth 14000
set_option maxHeartbeats 2200000

open SignedPrep

/-- Assemble the selected-team hardware record from the original returned
report cut, the immutable boot and owned deck, the measured public allocation
and the six scalar observations of the native report frame. -/
noncomputable def PrefixFinishRun.ofReportCut
    (src : ∀ u : Fin nteams, ReportAssignments (rc.cells u)) {description : ℕ}
    (cut : ReportArgumentCut (visited).reports (src t) cursor description)
    (bankControl : ℕ) (axis : Fin (sa.cube.n+1))
    (alloc : ReportAllocation sa.before sa.after (sa.cube.cellWriter (pub 0).val bankControl axis)
      reportL (rc.cells t) cursor)
    (sameFrame : (pub 0).val=A.frame)
    (header : HeaderSeed sa p pub raw t.val (visited).arguments.val.2.2)
    (deck : CubePacket.WordPrepared X sa.id pub (visited).owned.val.2.2)
    (inputs : OpenSuffix.Inputs)
    (openFields : OpenSuffix.Ready inputs (pub 0).val (readings (visited).owned.val.2.2) w ∧
      OpenSuffix.Placement inputs sa.cube sa.before (pub 0).val (readings (visited).owned.val.2.2))
    (markBounds : ∀ c∈rc.cells t, ∀ b∈c.bundles, ∀ g∈b.positions, g.parameter<2^w ∧ g.place<w)
    (offsets ctl live ports query guesses gates : ℕ)
    (addresses : sa.FinishAddresses A ctl reserve axes groups cap width w query guesses gates)
    (report : let bank := readings (visited).reports.val.2.2
      (FragmentRows.Layout.fromFrame (pub 0).val bank).Fits w bank ∧ bank ((pub 0).val+92)=ctl ∧
      (∀ i : Fin 37, bank (ctl+i.val)=sa.controls i.val) ∧
      (FragmentRows.Layout.fromFrame (pub 0).val bank).host.count=sa.cube.cables ∧
      bank ((pub 0).val+9) ≤ sa.cube.maxRows ∧ bank ((pub 0).val+11)=sa.cube.cells)
    {Orig : Type} (placed : ℕ → CellPacket.Placed Orig) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (production : let parts := (ScheduleClock.argumentVisitsEquiv pub mac (visited).reports.val.2.1
      (visited).reports.val.2.2).symm (visited).arguments
      ∃ input : ScheduleClock.SparseCallInput pub parts.2.1.val.2.2, ScheduleClock.ProducedRoster sa
        (sa.controlRows t.val (pub 0).val offsets ctl live ports) (readings parts.1.val.2.2) placed geom extra input)
    (codes : ∀ e,sa.id e=(id e).val) :
    PrefixFinishRun sa S pr control fieldWidth bodyCap id team a rc t
      (fun u => (reportAssignmentEquiv (rc.cells u)).symm (src u)) A p := by
  have placement : sa.SparsePlacement (pub 0).val ctl := sameFrame.symm ▸ addresses.place
  have count : (X).frame.count ≤ sa.p.report.vertices :=
    (CubeAllocation.team_count sa.cube (data).axis (Fin.val ∘ team) t.val).trans_eq addresses.vertices
  exact ⟨sa.cube.cellWriter (pub 0).val bankControl axis,description,cut.seed,cut.chosen,alloc,rfl,rfl,rfl,
    sameFrame,header,deck,
    inputs,openFields.2,openFields.1,addresses.wordPos,addresses.reportDim.le,addresses.reportWidth.le,
    markBounds,offsets,ctl,live,ports,placement.primary,addresses.sortedHi,placement.beforeControl,
    addresses.ctlHi,query,guesses,gates,placement,report.1,report.2.1,report.2.2.1,report.2.2.2.1,
    report.2.2.2.2.1,report.2.2.2.2.2,Orig,placed,geom,extra,production,codes,count,addresses.digitsFit.le,
    addresses.headerSize,addresses.position,addresses.endFit,addresses.teamsFit,addresses.widthFit⟩

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalOwnedPrefixAssembly.lean
section

/-! # Preserving the owned header through the selected report and sparse calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyRAM DiagonalTallyAllocation
open DiagonalTallyMaterialize DiagonalTallyCellReports RoutingISA DiagonalResidueRAM
open TeamContraction.ProcessorSlots TeamContraction.JointHeader TeamContraction.JointHeader.PositiveFields
open RoutingISA.SignedTaskArena RoutingISA.Evaluator FiniteEvaluator NativeAssignments
open scoped BigOperators Classical

open CompactMachine CellMacro.Generator

variable {D w : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    (sa : SignedTaskArena.Layout) {gen : Fragment IO} {n : ℕ} (S : PositiveTeam sa.id gen n w) (pr : S.Prefix) (control fieldWidth bodyCap : ℕ)
set_option quotPrecheck false
set_option autoImplicit false
local_atom "pub" => S.pub
local_atom "mac" => install gen n S.routines
local_atom "visited" => prefixVisits S pr
local_atom "reportL" => reportLayout sa.before sa.after (Fin.val (S.pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop
local_atom "nteams" => sa.cube.teams
variable {cell : N.Site → Fin sa.cube.cells}
    (id : TableEntry sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s → Fin sa.p.report.gadgets)
    (team : Fin sa.cube.header.d → Fin sa.cube.teams)
    (a : Path N cell sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.K sa.cube.s)
    (rc : ReceivedRows (fun _ : Fin sa.cube.teams => reportLayout sa.before sa.after (Fin.val (S.pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop) sa.cube.cells)
    (t : Fin sa.cube.teams)

local_atom "cursor" => sa.after.reportCursor
local_atom "data" => pathBanks a sa.cube.header.packetBase sa.cube.singleBank
local_atom "X" => gadgetLookup sa pub (Fin.val ∘ team) t.val D data

variable {reserve axes groups cap width : ℕ} (A : StartupArena)
    (p : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width)
local_atom "raw" => rawAddress A reserve axes groups cap


set_option synthInstance.maxSize 4000
set_option maxRecDepth 14000
set_option maxHeartbeats 2200000

open SignedPrep

/-- Starting at the actual owned cube and header, execute the selected
control, report and sparse argument programs. Their protected-memory bounds
supply the header at the return where the signed tally consumes it. -/
noncomputable def PrefixFinishRun.ofOwnedCut
    (src : ∀ u : Fin nteams, ReportAssignments (rc.cells u)) {description : ℕ}
    (cut : ReportArgumentCut (visited).reports (src t) cursor description)
    (offsets ctl live ports bundles bits₀ : ℕ)
    (owner : Fin bundles → Fin sa.cube.cells) (headers : Fin bundles → Packing.BottomReports.BundleHeader)
    (axis : Fin (sa.cube.n+1))
    (alloc : ReportAllocation sa.before sa.after (sa.cube.cellWriter (pub 0).val ctl axis)
      reportL (rc.cells t) cursor)
    (sameFrame : (pub 0).val=A.frame)
    (header : HeaderSeed sa p pub raw t.val (visited).owned.val.2.2)
    (deck : CubePacket.WordPrepared X sa.id pub (visited).owned.val.2.2)
    (openFields : OpenSuffix.Ready (sa.openInputs t.val (pub 0).val offsets ctl live ports bundles bits₀ owner headers) (pub 0).val (readings (visited).owned.val.2.2) w ∧
      OpenSuffix.Placement (sa.openInputs t.val (pub 0).val offsets ctl live ports bundles bits₀ owner headers) sa.cube sa.before (pub 0).val (readings (visited).owned.val.2.2))
    (markBounds : ∀ c∈rc.cells t, ∀ b∈c.bundles, ∀ g∈b.positions, g.parameter<2^w ∧ g.place<w)
    (query guesses gates : ℕ)
    (addresses : sa.FinishAddresses A ctl reserve axes groups cap width w query guesses gates)
    (report : let bank := readings (visited).reports.val.2.2
      (FragmentRows.Layout.fromFrame (pub 0).val bank).Fits w bank ∧ bank ((pub 0).val+92)=ctl ∧
      (∀ i : Fin 37, bank (ctl+i.val)=sa.controls i.val) ∧
      (FragmentRows.Layout.fromFrame (pub 0).val bank).host.count=sa.cube.cables ∧
      bank ((pub 0).val+9) ≤ sa.cube.maxRows ∧ bank ((pub 0).val+11)=sa.cube.cells)
    {Orig : Type} (placed : ℕ → CellPacket.Placed Orig) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (production : let parts := (ScheduleClock.argumentVisitsEquiv pub mac (visited).reports.val.2.1
      (visited).reports.val.2.2).symm (visited).arguments
      ∃ input : ScheduleClock.SparseCallInput pub parts.2.1.val.2.2, ScheduleClock.ProducedRoster sa
        (sa.controlRows t.val (pub 0).val offsets ctl live ports) (readings parts.1.val.2.2) placed geom extra input)
    (codes : ∀ e,sa.id e=(id e).val) :
    PrefixFinishRun sa S pr control fieldWidth bodyCap id team a rc t
      (fun u => (reportAssignmentEquiv (rc.cells u)).symm (src u)) A p := by
  have placement : sa.SparsePlacement (pub 0).val ctl := sameFrame.symm ▸ addresses.place
  let input := production.choose
  have issued := production.choose_spec
  have kept := ScheduleClock.keptToCalls_on_visits owner headers A visited axis openFields.2 openFields.1
    cut.seed alloc placement report.1 report.2.1 report.2.2.1 report.2.2.2.1 report.2.2.2.2.1
    report.2.2.2.2.2 addresses.endFit addresses.position addresses.controlAbove addresses.geometryAbove
    placed geom extra input issued
  rw [SignedPrep.visitsEquiv_outState] at kept
  have copied := kept.headerSeed p sameFrame addresses.headerSize header
  exact ofReportCut sa S pr control fieldWidth bodyCap id team a rc t A p src cut ctl axis alloc sameFrame
    copied deck _ openFields markBounds offsets ctl live ports query guesses gates addresses report
    placed geom extra ⟨input,issued⟩ codes

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCanonicalIndividualReturns.lean
section

/-! # Individual native returns from the supported core's canonical report family -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

/-- A successful chronological batch checks every privately indexed cell at
the same ordinal of its processor's returned report list. -/
theorem BatchReturns.cell {w n : ℕ} {l : ReportLayout} {ss : List (AssignedCell l)}
    {rs : List (ReportCell l)} {ts : List (List Bool × Bool)} (ok : BatchReturns w n ss rs ts)
    (i : ℕ) (hi : i<ss.length) (hj : i<rs.length) :
    ∃ ret,(ss[i]).Returns w n rs[i] ret := by
  induction ss generalizing rs ts i with
  | nil => simp at hi
  | cons s ss ih =>
    cases rs with
    | nil => simp at hj
    | cons r rs =>
      cases ts with
      | nil => exact False.elim ok
      | cons t ts =>
        cases i with
        | zero => exact ⟨t,ok.1⟩
        | succ i => exact ih ok.2 i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)

end DiagonalTallyCellReports

namespace Cube.Physical.NativeAssignments.ReceivedRows

open Crossing CellSparse Packing.CellAddresses Packing.BottomReports Packing.Inherited
open RoutingISA RoutingISA.Evaluator DiagonalTallyCellReports DiagonalResidueRAM

variable {D C ns ne np n d blocks b h K s T : ℕ} {P Team : Type} [Fintype P] {bits : P → ℕ}
    {l : ReportLayout} (R : ReceivedRows (fun _ : Fin T => l) C)
    (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (bottom : Fin C → List Bundle) (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)
local_atom "ss" => R.assigned N cell siteID edgeID portID state owners slot ports owner bottom q raw
local_atom "row" => R.assignedAt N cell siteID edgeID portID state owners slot ports owner bottom q raw
local_atom "eqv" => R.physicalReportEquiv N cell siteID edgeID portID state owners slot ports
  owner bottom q raw R.cells (fun _ => rfl)

/-- Each owned cell inherits the passing guard of its processor's array. -/
theorem assignedAt_passing {w₀ input : ℕ} (pass : ∀ t c,c∈ss t → c.Passing w₀ input)
    (j : Σ t,Fin (R.cells t).length) : (row j.1 j.2).Passing w₀ input :=
  pass j.1 _ (List.mem_ofFn.mpr ⟨j.2,rfl⟩)

/-- On the actual positive report proposal obtained by inverting the core's
own report map, every assigned cell has its genuine native private return.
The report stream includes all teams and carries the actual physical data. -/
theorem canonical_individual_returns {w₀ input : ℕ} (pass : ∀ t c,c∈ss t → c.Passing w₀ input) :
    let rr := canonicalReports ss pass
    let proposal := (eqv).symm rr
    ∀ j : (t : Fin T) × Fin (R.cells t).length,∃ ret,(row j.1 j.2).Returns w₀ input
      (R.reportedWithTape (R.sourceReportStream proposal) (fun _ => 0) (R.order j)) ret := by
  intro rr proposal j
  have returned := (nativeReports_iff ss pass rr).2 rfl
  obtain ⟨ts,batch⟩ := returned j.1
  have fixedRows : (proposal j.1).val=(rr j.1).val :=
    R.physicalReportEquiv_symm_rows N cell siteID edgeID portID state owners slot ports owner bottom q raw
      R.cells (fun _ => rfl) rr j.1
  rw [←fixedRows] at batch
  have left : j.2.val<(ss j.1).length := by simpa only [ReceivedRows.assigned,List.length_ofFn] using j.2.isLt
  have right : j.2.val<(proposal j.1).val.length := by rw [(proposal j.1).length]; exact j.2.isLt
  have found := batch.cell j.2.val left right
  rw [R.reportedWithTape_source proposal j.1 j.2]
  simpa only [ReceivedRows.assigned,List.getElem_ofFn,List.get_eq_getElem,Fin.val_cast] using found

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI

end
