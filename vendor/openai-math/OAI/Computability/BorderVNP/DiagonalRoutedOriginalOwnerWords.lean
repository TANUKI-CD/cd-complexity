-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.DiagonalCompletedReader
import OAI.Computability.BorderVNP.PackedHistoryEvaluation
import OAI.Computability.BorderVNP.FragmentDirectoryReturn
import OAI.Computability.BorderVNP.RoutingISASignedPrepReportDirectory
import OAI.Computability.BorderVNP.PackedRetainedFields
import OAI.Computability.BorderVNP.CubeLabelISASelect
import OAI.Computability.BorderVNP.DiagonalPinnedIssuedReportFrame
import OAI.Computability.BorderVNP.DiagonalSignedControlWordRoom
import OAI.Computability.BorderVNP.CubeRouteCompletedPreparation
import OAI.Computability.BorderVNP.DiagonalExternalFragmentLiveOrder
import OAI.Computability.BorderVNP.DiagonalCompletedColumnFiber
import OAI.Computability.BorderVNP.FragmentRowsSparseLaunch
import OAI.Computability.BorderVNP.FiniteEvaluatorCubeHostFits
import OAI.Computability.BorderVNP.DiagonalRegisteredOwnerCoordinates
import OAI.Computability.BorderVNP.DiagonalHostReportRectangles
import OAI.Computability.BorderVNP.DiagonalDemandFreeOwner
import OAI.Computability.BorderVNP.DiagonalCanonicalReportDirectory
import OAI.Computability.BorderVNP.DiagonalIssuedJointCharge
import OAI.Computability.BorderVNP.DiagonalRoutedSourceReports

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalBootedLeadPacket.lean
section

/-! # Lead reader input at the actual joint-header boot and supported positive prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP.BurstRAM RoutingISA RoutingISA.Pins ProcessorSlots

/-- Selecting the positive branch updates register ten. Every saved
register read by the broadcast frame and the full boot memory agree. -/
theorem BootHeaderState.branchRegister {w d : ℕ} {l : Pins.Layout} {F : ProcessorFields l} {f : BroadcastFrame}
    {A : AdviceLayout} {ref : ReferencePacket w d} {pub : Arg → Word w} {hdr : List Bool} {s : Bank w} {m : Memory w}
    (h : BootHeaderState F f A ref pub hdr s m) (flag : Word w) :
    BootHeaderState F f A ref pub hdr (Function.update s 10 flag) m := by
  refine ⟨h.input,h.frame,h.core,h.extension,h.entry,h.reference,h.header,?_⟩
  simpa [BroadcastFrame.Stable,readings,Function.update] using h.registers

end TeamContraction.JointHeader

namespace Diagonal

open Branch Crossing ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier ResidueRates
open DiagonalResidueRAM VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader RoutingISA.Evaluator
open CompactMachine CellMacro.Generator BorderVNP.Cube DiagonalTallyCellReports
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {e : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField e aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult w psize pc routines a link n ec : ℕ} (reader : ChosenReader chart (R+1) r mult w w psize)
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc 64 32 routines)
    (S : SiteData R r 64 32 w a) (fit : fitsWith physical 64 32 r w a R link n ec)
    (L : Routing.WireLayout (R+1) r link)
    (sa : Fin (R+1) → SignedTaskArena.Layout) (cable plan : Fin (R+1) → ℕ)
    (extension : Fin (R+1) → Fin 81 → Word w)
    (dir : Packing.Directory.Layout) (bootStripe geom : GeometryAdvice.Stripe)
    (bootBits geomBits : Fin (R+1) → List Bool) (strings : Fin dir.entries → Fin dir.description → Bool)
local_atom "bits" => (pairedTableParameters (k+1) s+2)*psize
local_atom "Q" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) psize w (e.Entry ⊕ ι))
local_atom "N" => Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
  (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))

/-- Install the ordinary and packed operands first, then read the packet at
the actual positive program's memory. The selected row is the spelling of
this native prefix's own pin guesses. -/
noncomputable def ChosenReader.leadPacketOfBootedSource {x b h j z : ℕ}
    (id : TableEntry x b h j z → ℕ) (gen : Fragment IO) (col : Fin bits → Bool)
    (ext : Exterior R r link → Bool) (header : List Bool) (positiveHeader : 0 < L.header)
    (copies : reader.packetBitCount ≤ r) (limit burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst) :
    let A := reader.startupArenaWith (n:=n) (reg:=64) physical a link L.header
    let starts := fun u : Fin (R+1) => (sa u).entry w Q N reader.gates
    let values := fun u : Fin (R+1) => (sa u).valuation w
    let totals := fun u : Fin (R+1) => (sa u).tallyBits
    let place := fun u : Fin (R+1) => ReaderPlacement.inArena A (values u) (starts u) (totals u) (extension u)
    let ordinary := withOrdinary S sa A cable plan (fun _ => Q) (fun _ => N) (fun _ => reader.gates)
    let site := reader.startupSitesWith physical P ordinary place fit dir bootStripe geom bootBits geomBits strings L.header
    let W := wiringWith physical P site bits link n ec fit
    let pack := fun u : Fin (R+1) => reader.packetAt (place u)
    let off := adviceOffsetWith physical r 32 64 w n
    let args := fun u : Fin (R+1) => A.unitAddresses off (pack u)
    let star := (args 0).starbase
    let f := W.transferFrame 0 L.header A.broadcastBase
    ∀ B : BootedPinStart gen W site.publicWords site.registers args col ext 0,
      ∀ next : PositiveContinuation id gen n (site.publicWords 0) B.start.routines B.start.bank B.memory B.pins B.used limit,
      let T := next.team burst cap B.frameFit
      ∀ p : T.Prefix,
      BootHeaderState (W.processorFields 0 col ext A.ibase A.hbase star) f (args 0).advice (pack 0)
        (site.publicWords 0) header B.out B.memory →
      A.next < 2^w → (sa 0).endAddress w Q N reader.gates < 2^w →
      ReaderKept A (6+3*reader.gates+Q) bits B.memory (B.pins p.1).val.2.2 p.2.val.2.2 →
      reader.LeadPacketAt (sa 0) A W T p p.1 col := by
  intro A starts values totals place ordinary site W pack off args star f B next T p stored ceiling endRoom kept
  have bounds := reader.chosen_packet_pin_bounds physical P site fit values starts totals extension L 0 positiveHeader copies ceiling
  have boot := stored.branchRegister (B.memory (W.transferFrame 0 (args 0).header (args 0).dst).dst)
  have inputs := SignedTaskArena.joint_ordinary S sa A cable plan (fun _ => Q) (fun _ => N) (fun _ => reader.gates)
    (reader.siteOperandsWith physical P ordinary place fit L.header) dir (freeStartWith physical r 32 64 w n)
    pack bootStripe geom bootBits geomBits strings 0
  exact ⟨extension 0,star,ext,f,off,A.copied,header,boot,(B.outputs p.1).1,inputs.2.2.2.2.2,
    bounds.1,bounds.2.1,bounds.2.2.1,bounds.2.2.2.1,bounds.2.2.2.2.1,bounds.2.2.2.2.2.1,
    bounds.2.2.2.2.2.2,endRoom,kept⟩


/-- Transport the real lead packet across the decoded pin spelling of a
reconstructed physical prefix. Only the lead team chooses these bits, so
applying the joint pin wiring to its inverse yields exactly the requested row. -/
def ChosenReader.LeadPacketAt.decodedRow {x b h j z sites t wires length : ℕ} {Edge : Type}
    {id : TableEntry x b h j z → ℕ} {gen : Fragment IO} {team : PositiveTeam id gen n w} {phase : team.Prefix}
    {l : SignedTaskArena.Layout} {A : StartupArena} {W : Wiring R sites t bits link wires length Edge}
    {row src col : Fin bits → Bool} (data : reader.LeadPacketAt l A W team phase row col)
    (ib hb sb : Fin (R+1) → ℕ)
    (digits : List.ofFn row=List.ofFn ((W.jointGuess ib hb sb).symm src 0)) :
    reader.LeadPacketAt l A W team phase src col := by
  have lead : (W.jointGuess ib hb sb).symm src 0=src := (W.jointGuess ib hb sb).apply_symm_apply src
  exact (List.ofFn_injective digits |>.trans lead) ▸ data

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalBootedLeadInput.lean
section

/-! # The pin reader specialized at a returned physical boot -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier ResidueRates
open DiagonalResidueRAM VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader RoutingISA.Evaluator
open CompactMachine CellMacro.Generator BorderVNP.Cube DiagonalTallyCellReports
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {e : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField e aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult w psize pc routines a link n ec : ℕ} (reader : ChosenReader chart (R+1) r mult w w psize)
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc 64 32 routines)
    (S : SiteData R r 64 32 w a) (fit : fitsWith physical 64 32 r w a R link n ec)
    (L : Routing.WireLayout (R+1) r link)
    (sa : Fin (R+1) → SignedTaskArena.Layout) (cable plan : Fin (R+1) → ℕ)
    (extension : Fin (R+1) → Fin 81 → Word w)
    (dir : Packing.Directory.Layout) (bootStripe geom : GeometryAdvice.Stripe)
    (bootBits geomBits : Fin (R+1) → List Bool) (strings : Fin dir.entries → Fin dir.description → Bool)
local_atom "bits" => (pairedTableParameters (k+1) s+2)*psize
local_atom "Q" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) psize w (e.Entry ⊕ ι))
local_atom "N" => Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
  (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))

/-- The supported lead reader on one concrete boot, after the physical
startup evidence and all address bounds have been checked. -/
def ChosenReader.ProtectedReader {sites t inner n : ℕ} {Edge : Type}
    (l : SignedTaskArena.Layout) (A : StartupArena) (G : Wiring R sites t bits link inner n Edge)
    {gen : Fragment IO} {pub : Fin (R+1) → Arg → Word w} {regs : Fin (R+1) → Bank w}
    {args : Fin (R+1) → UnitAddresses} {col : Fin bits → Bool} {ext : Exterior R sites link → Bool}
    (B : BootedPinStart gen G pub regs args col ext 0)
    (limit burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst) : Type :=
  ∀ next : PositiveContinuation l.id gen n (pub 0) B.start.routines B.start.bank B.memory B.pins B.used limit,
    let team := next.team burst cap B.frameFit
    ∀ p : team.Prefix, ReaderKept A (6+3*reader.gates+Q) bits B.memory (B.pins p.1).val.2.2 p.2.val.2.2 →
      reader.LeadPacketAt l A G team p p.1 col

/-- First specialize to the physical startup and its recovered
common header. Its resulting input operation works simultaneously
for every returning continuation and every later pin. -/
noncomputable def ChosenReader.leadPacketAfterBoot {x b h j z : ℕ}
    (id : TableEntry x b h j z → ℕ) (gen : Fragment IO) (col : Fin bits → Bool)
    (ext : Exterior R r link → Bool) (header : List Bool) (positiveHeader : 0 < L.header)
    (copies : reader.packetBitCount ≤ r) (limit burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst) :
    let A := reader.startupArenaWith (n:=n) (reg:=64) physical a link L.header
    let starts := fun u : Fin (R+1) => (sa u).entry w Q N reader.gates
    let values := fun u : Fin (R+1) => (sa u).valuation w
    let totals := fun u : Fin (R+1) => (sa u).tallyBits
    let place := fun u : Fin (R+1) => ReaderPlacement.inArena A (values u) (starts u) (totals u) (extension u)
    let ordinary := withOrdinary S sa A cable plan (fun _ => Q) (fun _ => N) (fun _ => reader.gates)
    let site := reader.startupSitesWith physical P ordinary place fit dir bootStripe geom bootBits geomBits strings L.header
    let W := wiringWith physical P site bits link n ec fit
    let pack := fun u : Fin (R+1) => reader.packetAt (place u)
    let off := adviceOffsetWith physical r 32 64 w n
    let args := fun u : Fin (R+1) => A.unitAddresses off (pack u)
    let star := (args 0).starbase
    let f := W.transferFrame 0 L.header A.broadcastBase
    ∀ B : BootedPinStart gen W site.publicWords site.registers args col ext 0,
      BootHeaderState (W.processorFields 0 col ext A.ibase A.hbase star) f (args 0).advice (pack 0)
        (site.publicWords 0) header B.out B.memory →
      A.next < 2^w → (sa 0).endAddress w Q N reader.gates < 2^w →
      ∀ next : PositiveContinuation id gen n (site.publicWords 0) B.start.routines B.start.bank B.memory B.pins B.used limit,
      let T := next.team burst cap B.frameFit
      ∀ p : T.Prefix, ReaderKept A (6+3*reader.gates+Q) bits B.memory (B.pins p.1).val.2.2 p.2.val.2.2 →
        reader.LeadPacketAt (sa 0) A W T p p.1 col := by
  intro A starts values totals place ordinary site W pack off args star f B stored ceiling endRoom next T p kept
  exact reader.leadPacketOfBootedSource physical P S fit L sa cable plan extension dir bootStripe geom bootBits geomBits
    strings id gen col ext header positiveHeader copies limit burst cap B next p stored ceiling endRoom kept

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPreparedCompletedPacket.lean
section

/-! # The actual accepted route supplies the lead packet of its own completion -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier ResidueRates
open DiagonalResidueRAM VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader RoutingISA.Evaluator
open CompactMachine CellMacro.Generator BorderVNP.Cube DiagonalTallyCellReports
open scoped Classical BigOperators
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 3000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
    [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
    {T r mult w pin : ℕ} (reader : ChosenReader chart (T+1) r mult w w pin)
local_atom "par" => pairedTableParameters (k+1) s
local_atom "J" => G.Entry ⊕ ι
local_atom "query" => Board.Physical par pin w J
local_atom "guess" => Guess (Fin par) reader.gridRank (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)
local_atom "bits" => (par+2)*pin
local_atom "dim" => par+Fintype.card J

variable {axes box lanes selectors symbols n sites time link inner length : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO} {Edge : Type}
    (l : SignedTaskArena.Layout) (A : StartupArena)
    (W : Wiring T sites time ((pairedTableParameters (k+1) s+2)*pin) link inner length Edge)

variable {X Hist : Type} {Route : Hist → Type} {Private : Hist → Type}
  {Report : (i : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → (q : Hist) → Route q → Type}
  {digits reserve groups cap : ℕ}
  (S : X → Fin (T+1) → PositiveTeam id gen n w)
  (joined : ∀ x (p : (u : Fin (T+1)) → (S x u).Prefix),
    JoinedCells (fun u => (S x u).pub) (fun u => (S x u).postMemory) (fun u => (S x u).generated) p)

variable (prep : JointBeforeCells S ≃ PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
    (Fin ((T+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*digits) → Bool) Route Report)
  (banks : ∀ f : PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
    (Fin ((T+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*digits) → Bool) Route Report, (joined (prep.symm f).1 (prep.symm f).2).Private ≃ Private f.2.1)
  {i : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool} {hist : Hist} {v : Route hist × Private hist}
  (rows : PreparedCellRows S joined prep banks i hist v)
  (fields : PositiveFields reserve axes groups cap (T+1) (pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)) digits)
  (H : rows.candidate.Completion fields)

/-- The canonical report and subtotal of this completion select a unique
original pre-call prefix. Its physical pinned Fourier packet yields the
post-call packet required for the column proof on that same candidate. -/
noncomputable def ChosenReader.completedPacketAtPrepared
    (col : Fin bits → Bool) (ib hb sb : Fin (T+1) → ℕ)
    (pdim : l.p.parameters=par) (gdim : Fintype.card J=l.p.report.gadgets) (teamCount : l.cube.teams=T+1)
    (protectedWords : ∀ u, H.Protected rows.candidate (PositiveFields.canonicalSubtotals digits H.rows) u l A)
    (lead : ∀ z : JointBeforeCells S, (row : Fin bits → Bool) ×
      reader.LeadPacketAt l A W (S z.1 0) (z.2 0) row col)
    (guessed : ∀ z : JointBeforeCells S, List.ofFn (lead z).1=List.ofFn (z.2 0).1)
    (decoded : ∀ f : PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
    (Fin ((T+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*digits) → Bool) Route Report, let z := prep.symm f
      List.ofFn (z.2 0).1=List.ofFn ((W.jointGuess ib hb sb).symm f.1 0)) :
    reader.CompletedPacket W rows.candidate H i col := by
  let claim := PositiveFields.canonicalSubtotals digits H.rows
  let reported := canonicalReports rows.candidate.assigned H.core
  let f : PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
    (Fin ((T+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*digits) → Bool) Route Report := ⟨i,hist,v.1,claim,rows.order.symm reported⟩
  let z := prep.symm f
  have packet := ChosenReader.LeadPacketAt.decodedRow reader (lead z).2 ib hb sb ((guessed z).trans (decoded f))
  exact ⟨fun _ => l,fun _ => A,protectedWords,pdim,gdim,teamCount,packet⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSupportedCompletedPacket.lean
section

/-! # The lead reader of the actual jointly supported teams -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier ResidueRates
open DiagonalResidueRAM VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader RoutingISA.Evaluator
open CompactMachine CellMacro.Generator BorderVNP.Cube DiagonalTallyCellReports
open scoped Classical BigOperators
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 3000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {common : CommonField G aux q k s ord} {chart : AdvisedBranch common}
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    {R r mult w pin : ℕ} (reader : ChosenReader chart (R+1) r mult w w pin)
local_atom "bits" => (pairedTableParameters (k+1) s+2)*pin
local_atom "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pin w (G.Entry ⊕ ι))
local_atom "dim" => pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)

variable (l : SignedTaskArena.Layout) (A : StartupArena)
    {sites time link inner n : ℕ} {Edge : Type} {gen : Fragment IO}
    (wire : Wiring R sites time ((pairedTableParameters (k+1) s+2)*pin) link inner n Edge)
    {pub : Fin (R+1) → Arg → Word w} {regs : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    (col : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool)
    (boot : (x : {ext // PositiveExterior wire args col w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen wire pub regs args col x.val u)
    (limit burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst)
    (next : (x : {ext // PositiveExterior wire args col w ext ∧ PinStart.preCallSupport (fun z u => (boot z u).start) l.id ext}) →
      (u : Fin (R+1)) → let b := boot ⟨x.val,x.property.1⟩ u
        PositiveContinuation l.id gen n (pub u) (TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n))
          b.start.bank b.memory b.pins b.used limit)

local_atom "teams" => BootedPinStart.supportedTeam l.id boot limit burst cap next

/-- Each jointly reached prefix already carries its actual pinned digits on
the lead team. Applying the boot reader and its native protected-memory return
gives the complete pre-finish packet on precisely those digits. -/
noncomputable def ChosenReader.supportedLeadPacket
    (source : ∀ x, reader.ProtectedReader l A wire (boot x 0) limit burst cap)
    (kept : ∀ z : JointBeforeCells teams, let b := boot ⟨z.1.val,z.1.property.1⟩ 0
      ReaderKept A (6+3*reader.gates+query) bits b.memory (b.pins (z.2 0).1).val.2.2 (z.2 0).2.val.2.2)
    (z : JointBeforeCells teams) : (row : Fin bits → Bool) × reader.LeadPacketAt l A wire (teams z.1 0) (z.2 0) row col :=
  ⟨(z.2 0).1,source ⟨z.1.val,z.1.property.1⟩ (next z.1 0) (z.2 0) (kept z)⟩

/-- The row supplied by a reached lead packet is the actual raw pin vector
of the positive prefix. -/
theorem ChosenReader.supportedLeadPacket_digits
    (source : ∀ x, reader.ProtectedReader l A wire (boot x 0) limit burst cap)
    (kept : ∀ z : JointBeforeCells teams, let b := boot ⟨z.1.val,z.1.property.1⟩ 0
      ReaderKept A (6+3*reader.gates+query) bits b.memory (b.pins (z.2 0).1).val.2.2 (z.2 0).2.val.2.2)
    (z : JointBeforeCells teams) :
    List.ofFn (reader.supportedLeadPacket l A wire col boot limit burst cap next source kept z).1 = List.ofFn (z.2 0).1 := rfl

local notation3 (prettyPrint := false) "runTeams" N:arg => BootedPinStart.supportedTeam l.id boot limit burst cap N

/-- The lead packet on each supported continuation and original checked
completion of this fixed boot. -/
def ChosenReader.SupportedColumnPackets : Type 1 :=
  ∀ (nextRun : (x : {ext // PositiveExterior wire args col w ext ∧ PinStart.preCallSupport (fun z u => (boot z u).start) l.id ext}) →
      (u : Fin (R+1)) → let b := boot ⟨x.val,x.property.1⟩ u
        PositiveContinuation l.id gen n (pub u) (TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n))
          b.start.bank b.memory b.pins b.used limit)
    {Hist : Type} {Route : Hist → Type} {Private : Hist → Type}
    {Report : (i : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → (q : Hist) → Route q → Type}
    {digits reserve groups capacity : ℕ}
    (joined : ∀ (x : {ext // PositiveExterior wire args col w ext ∧ PinStart.preCallSupport (fun z u => (boot z u).start) l.id ext}) (p : (u : Fin (R+1)) → ((runTeams nextRun) x u).Prefix),
      JoinedCells (fun u => ((runTeams nextRun) x u).pub) (fun u => ((runTeams nextRun) x u).postMemory) (fun u => ((runTeams nextRun) x u).generated) p)
    (prep : JointBeforeCells (runTeams nextRun) ≃ PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
      (Fin ((R+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*digits) → Bool) Route Report)
    (banks : ∀ f : PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
      (Fin ((R+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*digits) → Bool) Route Report,
      (joined (prep.symm f).1 (prep.symm f).2).Private ≃ Private f.2.1)
    {i : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool} {hist : Hist} {v : Route hist × Private hist}
    (rows : PreparedCellRows (runTeams nextRun) joined prep banks i hist v)
    (fields : PositiveFields reserve l.cube.n groups capacity (R+1) (pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)) digits)
    (H : rows.candidate.Completion fields)
    (ib hb sb : Fin (R+1) → ℕ)
    (_protectedWords : ∀ t,H.Protected rows.candidate (PositiveFields.canonicalSubtotals digits H.rows) t l A)
    (_kept : ∀ z : JointBeforeCells (runTeams nextRun), let b := boot ⟨z.1.val,z.1.property.1⟩ 0
      ReaderKept A (6+3*reader.gates+query) bits b.memory (b.pins (z.2 0).1).val.2.2 (z.2 0).2.val.2.2)
    (_decoded : ∀ f : PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
      (Fin ((R+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*digits) → Bool) Route Report, let z : JointBeforeCells (runTeams nextRun) := prep.symm f
      List.ofFn (z.2 0).1=List.ofFn ((wire.jointGuess ib hb sb).symm f.1 0)),
    reader.CompletedPacket wire rows.candidate H i col

/-- The same native return that completes the report core supplies its
post-call Fourier packet. Only the actual pin-digit readback is used to
interpret its original row. -/
noncomputable def ChosenReader.completedPacketAtSupported
    (source : ∀ x, reader.ProtectedReader l A wire (boot x 0) limit burst cap)
    (pdim : l.p.parameters = pairedTableParameters (k+1) s)
    (gdim : Fintype.card (G.Entry ⊕ ι)=l.p.report.gadgets) (nt : l.cube.teams=R+1)
    : reader.SupportedColumnPackets l A wire col boot limit burst cap := by
  intro nextRun Hist Route Private Report digits reserve groups capacity joined prep banks i hist v rows fields H ib hb sb
    protectedWords kept decoded
  exact reader.completedPacketAtPrepared l A wire (runTeams nextRun) joined prep banks rows fields H col ib hb sb pdim gdim nt protectedWords
    (reader.supportedLeadPacket l A wire col boot limit burst cap nextRun source kept)
    (reader.supportedLeadPacket_digits l A wire col boot limit burst cap nextRun source kept) decoded
/-- The protected completion of a real guarded bank and its exact original
column can be chosen together with the routed packet of that same completion. -/
theorem ChosenReader.guardedPacketsAtSupported
    (source : ∀ x, reader.ProtectedReader l A wire (boot x 0) limit burst cap)
    (pdim : l.p.parameters = pairedTableParameters (k+1) s)
    (gdim : Fintype.card (G.Entry ⊕ ι)=l.p.report.gadgets) (nt : l.cube.teams=R+1)
    (nextRun : (x : {ext // PositiveExterior wire args col w ext ∧ PinStart.preCallSupport (fun z u => (boot z u).start) l.id ext}) →
      (u : Fin (R+1)) → let b := boot ⟨x.val,x.property.1⟩ u
        PositiveContinuation l.id gen n (pub u) (TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n))
          b.start.bank b.memory b.pins b.used limit)
    {Hist : Type} {Route : Hist → Type} {Private : Hist → Type}
    {Report : (i : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → (q : Hist) → Route q → Type}
    {digits reserve groups capacity : ℕ}
    (joined : ∀ (x : {ext // PositiveExterior wire args col w ext ∧ PinStart.preCallSupport (fun z u => (boot z u).start) l.id ext}) (p : (u : Fin (R+1)) → ((runTeams nextRun) x u).Prefix),
      JoinedCells (fun u => ((runTeams nextRun) x u).pub) (fun u => ((runTeams nextRun) x u).postMemory) (fun u => ((runTeams nextRun) x u).generated) p)
    (prep : JointBeforeCells (runTeams nextRun) ≃ PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
      (Fin ((R+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*digits) → Bool) Route Report)
    (banks : ∀ f : PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
      (Fin ((R+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*digits) → Bool) Route Report,
      (joined (prep.symm f).1 (prep.symm f).2).Private ≃ Private f.2.1)
    {i : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool} {hist : Hist} {v : Route hist × Private hist}
    (rows : PreparedCellRows (runTeams nextRun) joined prep banks i hist v)
    (fields : PositiveFields reserve l.cube.n groups capacity (R+1) (pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)) digits)
    (actualRows : Fin (R+1) → Fin (pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)) → ℕ)
    (trueColumn : Fin (pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)) → ℕ)
    (completed : ∃ H : rows.candidate.Completion fields, H.rows=actualRows ∧
      (∀ proposal t,H.Protected rows.candidate proposal t l A) ∧ ∀ c, (∑ t,H.rows t c)=trueColumn c)
    (ib hb sb : Fin (R+1) → ℕ)
    (kept : ∀ z : JointBeforeCells (runTeams nextRun), let b := boot ⟨z.1.val,z.1.property.1⟩ 0
      ReaderKept A (6+3*reader.gates+query) bits b.memory (b.pins (z.2 0).1).val.2.2 (z.2 0).2.val.2.2)
    (decoded : ∀ f : PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
      (Fin ((R+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*digits) → Bool) Route Report, let z : JointBeforeCells (runTeams nextRun) := prep.symm f
      List.ofFn (z.2 0).1=List.ofFn ((wire.jointGuess ib hb sb).symm f.1 0)) :
    ∃ H : rows.candidate.Completion fields, Nonempty (reader.CompletedPacket wire rows.candidate H i col) ∧
      ∀ c,(∑ t,H.rows t c)=trueColumn c := by
  obtain ⟨H,_,safe,ok⟩ := completed
  refine ⟨H,⟨?_⟩,ok⟩
  exact reader.completedPacketAtSupported l A wire col boot limit burst cap source pdim gdim nt nextRun joined prep banks
    rows fields H ib hb sb (safe (PositiveFields.canonicalSubtotals digits H.rows)) kept decoded

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalDecodedGuardedPackets.lean
section

/-! # The completed guarded packet on the original history decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier ResidueRates
open DiagonalResidueRAM VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader RoutingISA.Evaluator
open CompactMachine CellMacro.Generator BorderVNP.Cube DiagonalTallyCellReports
open scoped Classical BigOperators
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 3000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {common : CommonField G aux q k s ord} {chart : AdvisedBranch common}
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    {R r mult w pin : ℕ} (reader : ChosenReader chart (R+1) r mult w w pin)
local_atom "bits" => (pairedTableParameters (k+1) s+2)*pin
local_atom "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pin w (G.Entry ⊕ ι))
local_atom "dim" => pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)

variable (l : SignedTaskArena.Layout) (A : StartupArena)
    {sites time link inner n : ℕ} {Edge : Type}
    (wire : Wiring R sites time ((pairedTableParameters (k+1) s+2)*pin) link inner n Edge)
    {pub : Fin (R+1) → Arg → Word w} {regs : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    (col : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool)
    (boot : (x : {ext // PositiveExterior wire args col w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver wire pub regs args col x.val u)
    (limit burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst)
open Routing BootedPinStart

/-- The prepared packet property on one fixed boot and live column,
with every accepted core indexed by the actual supported source decoder. -/
def ChosenReader.GuardedDecodedColumn : Prop :=
  ∀ (run : (x : {ext // PositiveExterior wire args col w ext ∧ PinStart.preCallSupport (fun z u => (boot z u).start) l.id ext}) →
      (u : Fin (R+1)) → let b := boot ⟨x.val,x.property.1⟩ u
        PositiveContinuation l.id SparseExterior.driver n (pub u)
          (TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n))
          b.start.bank b.memory b.pins b.used limit)
    {Hist : Type} {Route : Hist → Type} {Report : (Fin bits → Bool) → (h : Hist) → Route h → Type}
    {reserve groups capacity digits : ℕ}
    (L : WireLayout (R+1) sites link) (headerWidth : L.header=PositiveFields.width reserve l.cube.n groups capacity (R+1) dim digits)
    (enc : Hist ↪ (Fin reserve → Bool)) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u,(wire.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (decoder : PreparedHistoryDecoder SparseExterior.driver l.id wire pub regs col L headerWidth enc args fixed hw size base fit boot)
    (routed : ∀ (i : Fin bits → Bool) (h : Hist) (claim : Fin ((R+1)*dim*digits) → Bool),
      (Σ c : Physical.Broadcast l.cube.n groups capacity,
        ParsedPreCall wire args col L fixed hw size base fit headerWidth (fun x u => (boot x u).start)
          (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase)
          (fun _ _ => rfl) l.id i ⟨enc h,c,claim⟩) ≃ Σ v : Route h,Report i h v),
    let teams := BootedPinStart.supportedTeam l.id boot limit burst cap run
    let prep := (decoder.supported limit burst cap run Route Report routed).val
    ∀ {Private : Hist → Type}
      (joined : ∀ x (p : (u : Fin (R+1)) → (teams x u).Prefix),
        JoinedCells (fun u => (teams x u).pub) (fun u => (teams x u).postMemory) (fun u => (teams x u).generated) p)
      (banks : ∀ f : PreparedFields (Fin bits → Bool) Hist (Fin ((R+1)*dim*digits) → Bool) Route Report,
        (joined (prep.symm f).1 (prep.symm f).2).Private ≃ Private f.2.1)
      {i : Fin bits → Bool} {hist : Hist} {v : Route hist × Private hist}
      (rows : PreparedCellRows teams joined prep banks i hist v)
      (fields : PositiveFields reserve l.cube.n groups capacity (R+1) dim digits)
      (actualRows : Fin (R+1) → Fin dim → ℕ) (trueColumn : Fin dim → ℕ),
      (∃ H : rows.candidate.Completion fields,H.rows=actualRows ∧ (∀ proposed t,H.Protected rows.candidate proposed t l A) ∧
        ∀ c,(∑ t,H.rows t c)=trueColumn c) →
      (∀ z : JointBeforeCells teams, let b := boot ⟨z.1.val,z.1.property.1⟩ 0
        ReaderKept A (6+3*reader.gates+query) bits b.memory (b.pins (z.2 0).1).val.2.2 (z.2 0).2.val.2.2) →
      ∃ H : rows.candidate.Completion fields, Nonempty (reader.CompletedPacket wire rows.candidate H i col) ∧
        ∀ c,(∑ t,H.rows t c)=trueColumn c

/-- A source history decoder supplies the pinned lead row on the very
preparation equivalence used to construct the original routed candidate.
The proof selects the completed report bank once on that same prefix. -/
theorem ChosenReader.guardedPacketsAtDecoded
    (source : ∀ x, reader.ProtectedReader l A wire (boot x 0) limit burst cap)
    (pdim : l.p.parameters=pairedTableParameters (k+1) s)
    (gdim : Fintype.card (G.Entry ⊕ ι)=l.p.report.gadgets) (nt : l.cube.teams=R+1)
    : reader.GuardedDecodedColumn l A wire col boot limit burst cap := by
  intro run Hist Route Report reserve groups capacity digits L headerWidth enc fixed hw size base fit decoder routed
    teams prep Private joined banks i hist v rows fields actualRows trueColumn completed kept
  exact reader.guardedPacketsAtSupported l A wire col boot limit burst cap source pdim gdim nt run
    joined prep banks rows fields actualRows trueColumn completed (fun u => (args u).ibase) (fun u => (args u).hbase)
    (fun u => (args u).starbase) kept (decoder.supportedLeadDigits routed limit burst cap run)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalIssuedDecoderPackets.lean
section

/-! # Completed packets on an already installed history decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier ResidueRates
open DiagonalResidueRAM VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader RoutingISA.Evaluator
open CompactMachine CellMacro.Generator BorderVNP.Cube DiagonalTallyCellReports
open scoped Classical BigOperators
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 3000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {common : CommonField G aux q k s ord} {chart : AdvisedBranch common}
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    {R r mult w pin : ℕ} (reader : ChosenReader chart (R+1) r mult w w pin)
local_atom "bits" => (pairedTableParameters (k+1) s+2)*pin
local_atom "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pin w (G.Entry ⊕ ι))
local_atom "dim" => pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)

variable (l : SignedTaskArena.Layout) (A : StartupArena)
    {sites time link inner n : ℕ} {Edge : Type}
    (wire : Wiring R sites time ((pairedTableParameters (k+1) s+2)*pin) link inner n Edge)
    {pub : Fin (R+1) → Arg → Word w} {regs : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    (col : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool)
    (boot : (x : {ext // PositiveExterior wire args col w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver wire pub regs args col x.val u)
    (limit burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst)
open Routing BootedPinStart

/-- The guarded packet property with the source history decoder already
fixed, before the routed source, supported continuation and private report
bits are selected. -/
def ChosenReader.GuardedIssuedDecoder
    {Hist : Type}
    {reserve groups capacity digits : ℕ}
    {L : WireLayout (R+1) sites link} {headerWidth : L.header=PositiveFields.width reserve l.cube.n groups capacity (R+1) dim digits}
    {enc : Hist ↪ (Fin reserve → Bool)} {fixed : Block (R+1)} {hw : 0<w}
    {size : ∀ u, (args u).header=L.header} {base : Fin (R+1) → ℕ}
    {fit : ∀ u,(wire.transferFrame u (args u).header (args u).dst).Fits w (base u)}
    (decoder : PreparedHistoryDecoder SparseExterior.driver l.id wire pub regs col L headerWidth enc args fixed hw size base fit boot)
    : Prop :=
  ∀ (run : (x : {ext // PositiveExterior wire args col w ext ∧ PinStart.preCallSupport (fun z u => (boot z u).start) l.id ext}) →
      (u : Fin (R+1)) → let b := boot ⟨x.val,x.property.1⟩ u
        PositiveContinuation l.id SparseExterior.driver n (pub u)
          (TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n))
          b.start.bank b.memory b.pins b.used limit)
    {Route : Hist → Type} {Report : (Fin bits → Bool) → (h : Hist) → Route h → Type}
    (routed : ∀ (i : Fin bits → Bool) (h : Hist) (claim : Fin ((R+1)*dim*digits) → Bool),
      (Σ c : Physical.Broadcast l.cube.n groups capacity,
        ParsedPreCall wire args col L fixed hw size base fit headerWidth (fun x u => (boot x u).start)
          (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase)
          (fun _ _ => rfl) l.id i ⟨enc h,c,claim⟩) ≃ Σ v : Route h,Report i h v),
    let teams := BootedPinStart.supportedTeam l.id boot limit burst cap run
    let prep := (decoder.supported limit burst cap run Route Report routed).val
    ∀ {Private : Hist → Type}
      (joined : ∀ x (p : (u : Fin (R+1)) → (teams x u).Prefix),
        JoinedCells (fun u => (teams x u).pub) (fun u => (teams x u).postMemory) (fun u => (teams x u).generated) p)
      (banks : ∀ f : PreparedFields (Fin bits → Bool) Hist (Fin ((R+1)*dim*digits) → Bool) Route Report,
        (joined (prep.symm f).1 (prep.symm f).2).Private ≃ Private f.2.1)
      {i : Fin bits → Bool} {hist : Hist} {v : Route hist × Private hist}
      (rows : PreparedCellRows teams joined prep banks i hist v)
      (fields : PositiveFields reserve l.cube.n groups capacity (R+1) dim digits)
      (actualRows : Fin (R+1) → Fin dim → ℕ) (trueColumn : Fin dim → ℕ),
      (∃ H : rows.candidate.Completion fields,H.rows=actualRows ∧ (∀ proposed t,H.Protected rows.candidate proposed t l A) ∧
        ∀ c,(∑ t,H.rows t c)=trueColumn c) →
      (∀ z : JointBeforeCells teams, let b := boot ⟨z.1.val,z.1.property.1⟩ 0
        ReaderKept A (6+3*reader.gates+query) bits b.memory (b.pins (z.2 0).1).val.2.2 (z.2 0).2.val.2.2) →
      ∃ H : rows.candidate.Completion fields, Nonempty (reader.CompletedPacket wire rows.candidate H i col) ∧
        ∀ c,(∑ t,H.rows t c)=trueColumn c

/-- Specialize a checked guarded column to the particular decoder already
installed by the calendar on these original boots. -/
theorem ChosenReader.guardedPacketsOnIssuedDecoder
    (attached : reader.GuardedDecodedColumn l A wire col boot limit burst cap)
    {Hist : Type}
    {reserve groups capacity digits : ℕ}
    {L : WireLayout (R+1) sites link} {headerWidth : L.header=PositiveFields.width reserve l.cube.n groups capacity (R+1) dim digits}
    {enc : Hist ↪ (Fin reserve → Bool)} {fixed : Block (R+1)} {hw : 0<w}
    {size : ∀ u, (args u).header=L.header} {base : Fin (R+1) → ℕ}
    {fit : ∀ u,(wire.transferFrame u (args u).header (args u).dst).Fits w (base u)}
    (decoder : PreparedHistoryDecoder SparseExterior.driver l.id wire pub regs col L headerWidth enc args fixed hw size base fit boot)
    : reader.GuardedIssuedDecoder l A wire col boot limit burst cap decoder := by
  intro run Route Report routed
  exact attached run L headerWidth enc fixed hw size base fit decoder routed

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalGuardedPreparedColumn.lean
section

/-! # The checked packet after fixing the actual prepared equivalence -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier ResidueRates
open DiagonalResidueRAM VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader RoutingISA.Evaluator
open CompactMachine CellMacro.Generator BorderVNP.Cube DiagonalTallyCellReports
open scoped Classical BigOperators
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 3000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {common : CommonField G aux q k s ord} {chart : AdvisedBranch common}
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    {R r mult w pin : ℕ} (reader : ChosenReader chart (R+1) r mult w w pin)
local_atom "bits" => (pairedTableParameters (k+1) s+2)*pin
local_atom "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pin w (G.Entry ⊕ ι))
local_atom "dim" => pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)

variable (l : SignedTaskArena.Layout) (A : StartupArena)
    {sites time link inner n : ℕ} {Edge : Type}
    (wire : Wiring R sites time ((pairedTableParameters (k+1) s+2)*pin) link inner n Edge)
    {pub : Fin (R+1) → Arg → Word w} {regs : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    (col : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool)
    (boot : (x : {ext // PositiveExterior wire args col w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver wire pub regs args col x.val u)
    (limit burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst)
open Routing BootedPinStart

/-- The last packet after the continuation and the original prepared reader
equivalence have already been fixed. It retains the same physical prefix for
every possible report proposal. -/
def ChosenReader.GuardedPreparedColumn
    (run : (x : {ext // PositiveExterior wire args col w ext ∧ PinStart.preCallSupport (fun z u => (boot z u).start) l.id ext}) →
      (u : Fin (R+1)) → let b := boot ⟨x.val,x.property.1⟩ u
        PositiveContinuation l.id SparseExterior.driver n (pub u)
          (TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n))
          b.start.bank b.memory b.pins b.used limit)
    (reserve groups capacity digits : ℕ) {Hist : Type} {Route : Hist → Type}
    {Report : (Fin bits → Bool) → (h : Hist) → Route h → Type}
    (prep : JointBeforeCells (BootedPinStart.supportedTeam l.id boot limit burst cap run) ≃
      PreparedFields (Fin bits → Bool) Hist (Fin ((R+1)*dim*digits) → Bool) Route Report) : Prop :=
    let teams := BootedPinStart.supportedTeam l.id boot limit burst cap run
    ∀ {Private : Hist → Type}
      (joined : ∀ x (p : (u : Fin (R+1)) → (teams x u).Prefix),
        JoinedCells (fun u => (teams x u).pub) (fun u => (teams x u).postMemory) (fun u => (teams x u).generated) p)
      (banks : ∀ f : PreparedFields (Fin bits → Bool) Hist (Fin ((R+1)*dim*digits) → Bool) Route Report,
        (joined (prep.symm f).1 (prep.symm f).2).Private ≃ Private f.2.1)
      {i : Fin bits → Bool} {hist : Hist} {v : Route hist × Private hist}
      (rows : PreparedCellRows teams joined prep banks i hist v)
      (fields : PositiveFields reserve l.cube.n groups capacity (R+1) dim digits)
      (actualRows : Fin (R+1) → Fin dim → ℕ) (trueColumn : Fin dim → ℕ),
      (∃ H : rows.candidate.Completion fields,H.rows=actualRows ∧ (∀ proposed t,H.Protected rows.candidate proposed t l A) ∧
        ∀ c,(∑ t,H.rows t c)=trueColumn c) →
      (∀ z : JointBeforeCells teams, let b := boot ⟨z.1.val,z.1.property.1⟩ 0
        ReaderKept A (6+3*reader.gates+query) bits b.memory (b.pins (z.2 0).1).val.2.2 (z.2 0).2.val.2.2) →
      ∃ H : rows.candidate.Completion fields, Nonempty (reader.CompletedPacket wire rows.candidate H i col) ∧
        ∀ c,(∑ t,H.rows t c)=trueColumn c

/-- The packet on a checked decoder is a packet on exactly its returned
preparation, including every independent native subtotal and report. -/
theorem ChosenReader.preparedPacketsOnIssued
    {Hist : Type}
    {reserve groups capacity digits : ℕ}
    {L : WireLayout (R+1) sites link} {headerWidth : L.header=PositiveFields.width reserve l.cube.n groups capacity (R+1) dim digits}
    {enc : Hist ↪ (Fin reserve → Bool)} {fixed : Block (R+1)} {hw : 0<w}
    {size : ∀ u, (args u).header=L.header} {base : Fin (R+1) → ℕ}
    {fit : ∀ u,(wire.transferFrame u (args u).header (args u).dst).Fits w (base u)}
    (decoder : PreparedHistoryDecoder SparseExterior.driver l.id wire pub regs col L headerWidth enc args fixed hw size base fit boot)
    (issued : reader.GuardedIssuedDecoder l A wire col boot limit burst cap decoder)
    (run : (x : {ext // PositiveExterior wire args col w ext ∧ PinStart.preCallSupport (fun z u => (boot z u).start) l.id ext}) →
      (u : Fin (R+1)) → let b := boot ⟨x.val,x.property.1⟩ u
        PositiveContinuation l.id SparseExterior.driver n (pub u)
          (TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n))
          b.start.bank b.memory b.pins b.used limit)
    {Route : Hist → Type} {Report : (Fin bits → Bool) → (h : Hist) → Route h → Type}
    (routed : ∀ (i : Fin bits → Bool) (h : Hist) (claim : Fin ((R+1)*dim*digits) → Bool),
      (Σ c : Physical.Broadcast l.cube.n groups capacity,
        ParsedPreCall wire args col L fixed hw size base fit headerWidth (fun x u => (boot x u).start)
          (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase)
          (fun _ _ => rfl) l.id i ⟨enc h,c,claim⟩) ≃ Σ v : Route h,Report i h v) :
    reader.GuardedPreparedColumn l A wire col boot limit burst cap run reserve groups capacity digits
      (decoder.supported limit burst cap run Route Report routed).val :=
  issued run routed

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalGuardedPreparationTransport.lean
section

/-! # Guarded packets along the original preparation equality -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier ResidueRates
open DiagonalResidueRAM VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader RoutingISA.Evaluator
open CompactMachine CellMacro.Generator BorderVNP.Cube DiagonalTallyCellReports
open scoped Classical BigOperators
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 3000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {common : CommonField G aux q k s ord} {chart : AdvisedBranch common}
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    {R r mult w pin : ℕ} (reader : ChosenReader chart (R+1) r mult w w pin)
local_atom "bits" => (pairedTableParameters (k+1) s+2)*pin
local_atom "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pin w (G.Entry ⊕ ι))
local_atom "dim" => pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)

variable (l : SignedTaskArena.Layout) (A : StartupArena)
    {sites time link inner n : ℕ} {Edge : Type}
    (wire : Wiring R sites time ((pairedTableParameters (k+1) s+2)*pin) link inner n Edge)
    {pub : Fin (R+1) → Arg → Word w} {regs : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    (col : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool)
    (boot : (x : {ext // PositiveExterior wire args col w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver wire pub regs args col x.val u)
    (limit burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst)
open Routing BootedPinStart

/-- Transport the protected packet using the identified physical preparation.
The equality determines the original routed inverse and all report witnesses. -/
theorem ChosenReader.preparedPacketsAlong
    {Hist : Type}
    {reserve groups capacity digits : ℕ}
    {L : WireLayout (R+1) sites link} {headerWidth : L.header=PositiveFields.width reserve l.cube.n groups capacity (R+1) dim digits}
    {enc : Hist ↪ (Fin reserve → Bool)} {fixed : Block (R+1)} {hw : 0<w}
    {size : ∀ u, (args u).header=L.header} {base : Fin (R+1) → ℕ}
    {fit : ∀ u,(wire.transferFrame u (args u).header (args u).dst).Fits w (base u)}
    (decoder : PreparedHistoryDecoder SparseExterior.driver l.id wire pub regs col L headerWidth enc args fixed hw size base fit boot)
    (issued : reader.GuardedIssuedDecoder l A wire col boot limit burst cap decoder)
    (run : (x : {ext // PositiveExterior wire args col w ext ∧ PinStart.preCallSupport (fun z u => (boot z u).start) l.id ext}) →
      (u : Fin (R+1)) → let b := boot ⟨x.val,x.property.1⟩ u
        PositiveContinuation l.id SparseExterior.driver n (pub u)
          (TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n))
          b.start.bank b.memory b.pins b.used limit)
    {Route : Hist → Type} {Report : (Fin bits → Bool) → (h : Hist) → Route h → Type}
    {routed : ∀ (i : Fin bits → Bool) (h : Hist) (claim : Fin ((R+1)*dim*digits) → Bool),
      (Σ c : Physical.Broadcast l.cube.n groups capacity,
        ParsedPreCall wire args col L fixed hw size base fit headerWidth (fun x u => (boot x u).start)
          (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase)
          (fun _ _ => rfl) l.id i ⟨enc h,c,claim⟩) ≃ Σ v : Route h,Report i h v}
    {prep : JointBeforeCells (BootedPinStart.supportedTeam l.id boot limit burst cap run) ≃
      PreparedFields (Fin bits → Bool) Hist (Fin ((R+1)*dim*digits) → Bool) Route Report}
    (same : prep = (decoder.supported limit burst cap run Route Report routed).val) :
    reader.GuardedPreparedColumn l A wire col boot limit burst cap run reserve groups capacity digits prep := by
  rw [same]
  refine fun {Private} => ?_
  exact reader.preparedPacketsOnIssued l A wire col boot limit burst cap decoder issued run routed (Private:=Private)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalFragmentNativeWords.lean
section

/-! # Sparse exterior sources in a genuine recovered owned-group execution -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open VPVNP BurstRAM Crossing TeamContraction RoutingISA RoutingISA.Transmission RoutingISA.Pins Routing
open Packing Packing.CellAddresses BorderVNP.Cube Cube.Physical Cube.Scatter Cube.NativeIntervals
open Cube.HostAddress Cube.HostScatter Cube.TeamRows Cube.Tally Scatter.Assignment
open Diagonal.Layout DiagonalTallyPacketEmit FiniteEvaluator

variable {R r t pins link inner n W V g entries desc D C m nP M : ℕ}
    {Edge : Type} {G : Wiring R r t pins link inner n Edge}
    {inputPin : Fin pins → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory W} {ib hb sb : Fin (R+1) → ℕ}
    {layout : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar W}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

local_atom "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local_atom "dir" => freeDirectory R r (G.program.length+t) link V g entries desc

variable {f : ReturnedDelivery G inputPin ext wire
    (freeDirectory R r (G.program.length+t) link V g entries desc) pp lp owner origin stride H
    (fun u => G.pinLayout u (ib u) (hb u) (sb u))}
    (writer : SharedWriters f layout src) (symbols : SymbolFrame layout (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f layout src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows layout group) q)
    (N : Network D (FreeBlock R V) (fun _ => g)) (cell : N.Site → Fin C)
    (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin nP)
    {il : NativeIntervals.Layout} (ord : N.CrossingEdge cell ≃ Fin M) {row : Fin M ↪o Fin il.count}
    (label : Fin C → Label (ar.n+1) ar.header.d)
    {before scan : Fin (R+1) → ℕ → ℕ} {hz : ar.header.d^(ar.n+1) = il.alphabet}

set_option quotPrecheck false in
local_atom "axis" => chosen ar.b ar.s q.1
local_atom "host" => hostLayout F.pub F.output

variable (tab : HostTables (blocks := ar.header.blocks) (b := ar.b) (h := ar.h) (K := ar.K) (s := ar.s)
    N cell edgeID portID il ord row label (chosen ar.b ar.s q.1) group Fin.valEmbedding F.pub F.output origin stride before scan hz)
    (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
      (crossWidth N cell ∘ ord.symm) u ≤ ar.header.blocks*(ar.h*ar.b))

set_option quotPrecheck false in
local_atom "single" => fun x => lookup q.2 (.inl x)
set_option quotPrecheck false in
local_atom "bitsAtEnd" => fun side j => readEnd single (demands q.2) side (packedSlotEmbedding N cell ord label ar.header.blocks (ar.h*ar.b) cap j)

include writer symbols handoff receipt tab in
/-- Every actual host destination contains the one recovered physical assignment's
endpoint bit or the program's true raw literal/substitution. The two ordered
fields need no input convention on their unused and padded lanes. -/
theorem native_source_words_at_inputs (hg : 0 < g) (room : r*(2*(G.program.length+t)+R*link) ≤ V*g)
    (place : LivePlacement N cell edgeID portID lp) (input : Fin pins → Bool)
    (subst : ∀ u, SubstitutionAt (PL u) (extendGuess input) (H u).initial)
    (assigned : ∀ z : FreePort R r (G.program.length+t),
      let c := cell (N.attach (freeLane hg room z).1)
      owner c.val=group (label c axis))
    (pointers : ∀ t, (host t).packets = ar.header.packetBase ∧ (host t).singles = ar.singleBank)
    (bank : origin = ar.cellBank) (step : stride = ar.cellStride) (cells : C ≤ ar.cells) :
    SourceWords N cell edgeID portID hg room lp origin stride (freeBits G input) bitsAtEnd
      (hostWords label axis group F.pub F.output) := by
  have packets : (fun t => (host t).packets) = fun _ => ar.header.packetBase := funext fun t => (pointers t).1
  have singles : (fun t => (host t).singles) = fun _ => ar.singleBank := funext fun t => (pointers t).2
  have banks : EndBanks axis group (fun t => (host t).packets) (fun t => (host t).singles)
      (fun t => readings (F.output t)) single (demands q.2) ar.K ar.s := by
    rw [packets,singles,←receipt.allocation]
    exact receipt.recovered.endBanks
  constructor
  · intro side e j
    exact host_crossing_word N cell edgeID portID il ord row label axis group Fin.valEmbedding F.pub F.output
      origin stride tab banks cap side e j
  · intro z a c
    let pos := laneAddress lp a
    let who := group (label c axis)
    let addr := origin+c.val*stride+pos.2
    have atCell : pos.1 = c.val := congrArg Prod.fst (place a.1)
    have atPos := placedOrdinal N cell edgeID portID place c ⟨a.1,rfl⟩ a.2
    change pos = _ at atPos
    have limit : pos.2 < suppliedSize N cell c := by rw [atPos]; exact Fin.isLt _
    have kept := host_prefix_free_lane N cell edgeID portID place (tab.cables who) origin stride
      (tab.bases who) tab.room (host who).count le_rfl a
    dsimp only at kept
    change (host who).prefix (readings (F.output who)) (host who).count
      (origin+pos.1*stride+pos.2) = readings (F.output who) (origin+pos.1*stride+pos.2) at kept
    rw [atCell] at kept
    have high : ar.publicBase ≤ origin := bank ▸ (ar.separated.2.2.2.1.trans (Nat.le_add_right ..))
    have below : addr < ar.stop := by
      change origin+c.val*stride+pos.2 < _
      rw [bank,step]
      exact FragmentRows.cell_address (c.isLt.trans_le cells) (step ▸ limit.trans_le (tab.room c))
    have old := writer.owned_delivery_word symbols handoff receipt who addr (by dsimp [addr]; omega) (.inl below)
    have field := received_free_word f hg room input subst z
    have posOwner : owner pos.1 = who := (congrArg owner atCell).trans (assigned z)
    dsimp only at field
    change (H (owner pos.1)).history.val.2.2 (origin+pos.1*stride+(lp (a.1.1.val*V+a.1.2.val)).2+a.2.val) =
      Fin.ofNat _ (freeBits G input z).toNat at field
    rw [posOwner,atCell,Nat.add_assoc] at field
    have word : (H who).history.val.2.2 addr = Fin.ofNat _ (freeBits G input z).toNat := field
    have lim : 1 < 2^W := Nat.one_lt_pow f.word.ne' (by decide)
    refine kept.trans ((congrArg Fin.val (old.trans word)).trans ?_)
    cases freeBits G input z <;> simp [Nat.mod_eq_of_lt lim]

include writer symbols handoff receipt tab in
/-- A global receiving schedule also supplies the lane-specific owner reads. -/
theorem native_source_words (hg : 0 < g) (room : r*(2*(G.program.length+t)+R*link) ≤ V*g)
    (place : LivePlacement N cell edgeID portID lp) (input : Fin pins → Bool)
    (subst : ∀ u, SubstitutionAt (PL u) (extendGuess input) (H u).initial)
    (assigned : ∀ c : Fin C, owner c.val = group (label c axis))
    (pointers : ∀ t, (host t).packets = ar.header.packetBase ∧ (host t).singles = ar.singleBank)
    (bank : origin = ar.cellBank) (step : stride = ar.cellStride) (cells : C ≤ ar.cells) :
    SourceWords N cell edgeID portID hg room lp origin stride (freeBits G input) bitsAtEnd
      (hostWords label axis group F.pub F.output) := by
  exact native_source_words_at_inputs writer symbols handoff receipt N cell edgeID portID ord label tab cap hg room place
    input subst (fun z => assigned (cell (N.attach (freeLane hg room z).1))) pointers bank step cells

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeHostPointers.lean
section

/-! # The host scatter's original and returned public operands

The static host table pointers and packet strides are words of the selected
signed reference packet. The packet base and number of blocks are loaded
indirectly through the installed secondary header. The native directory,
transmission, and owned-group returns preserve these particular reads.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeAllocation

open VPVNP.BurstRAM BorderVNP.Cube RoutingISA RoutingISA.Transmission LocalRow PackedHistoryCircuit

/-- Primary-frame positions of the fixed host addresses and packet shape. -/
def hostPointerFields : List ℕ := [48,56,58,72,88,91,93,94]

/-- All eight length-only operands have their allocated values in this actual memory. -/
def HostPointers (a : CubeArena.Layout) (frame : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ k ∈ hostPointerFields, ∀ value, a.operand k = some value → mem (frame+k) = value

private theorem pointer_fit {w : ℕ} (a : CubeArena.Layout)
    (room : a.stop < 2^w) (fixed : templateLimit a.n a.b a.h a.K a.s < 2^w)
    {k v : ℕ} (field : k ∈ hostPointerFields) (operand : a.operand k = some v) : v < 2^w := by
  obtain ⟨_,labels,group,pair,host,records,reserved,endRoom⟩ := a.writer_order
  have ordPower : a.ordinalBase+a.cables=a.powerBase := rfl
  have powerGroup : a.powerBase+(a.n+1)≤a.groupWeights := a.group_order.2.2.2.2.2.2.2.1
  have alpha : a.dataMean+a.alphabet=a.widthBase := rfl
  have widthOrd : a.widthBase≤a.ordinalBase := Nat.le_add_right ..
  have single := a.separated.2.1
  have vertex : a.vertexBase ≤ a.publicBase := Nat.le_add_right ..
  have selector := selector_room a.n a.b a.h a.K a.s
  unfold templateLimit at fixed
  simp only [hostPointerFields,List.mem_cons,List.not_mem_nil,or_false] at field
  rcases field with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [CubeArena.Layout.operand,Option.some.injEq] at operand <;> subst v <;> omega

variable {w : ℕ} (task : SignedTaskArena.Layout) (old : Fin 81 → Word w) (D : Packing.Directory.Layout)
variable (origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell : ℕ)

local_atom "selected" => signedProfileExtension task old D origin edges cells raw team subtotalWidth fresh profile gates outputs width off ell

/-- Each of the host words keeps its exact unsigned spelling through the signed
report, geometry, directory and header overlays of the one physical literal. -/
theorem signed_host_pointer (i : Fin 81) (field : 31+i.val ∈ hostPointerFields) (v : ℕ)
    (operand : task.cube.operand (31+i.val)=some v)
    (room : task.cube.stop < 2^w) (fixed : templateLimit task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s < 2^w) :
    (selected i).val = v := by
  have range := pointer_fit task.cube room fixed field operand
  rw [signedProfileExtension_taskWord,task.extension_cube,CubeArena.Layout.extension,operand,Option.elim_some]
  · exact Nat.mod_eq_of_lt range
  all_goals
    simp only [hostPointerFields,List.mem_cons,List.not_mem_nil,or_false,not_or] at field ⊢
    omega

/-- Any genuine boot of this selected reference packet has all the static host
words. Only those eight addresses will be transported to the physical scatter. -/
theorem host_pointers_boot {pub : Arg → Word w} {f : BroadcastFrame} {bits : List Bool} {m : Memory w}
    (pins : BootPins pub f selected bits m) (room : task.cube.stop < 2^w)
    (fixed : templateLimit task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s < 2^w) :
    HostPointers task.cube (pub 0).val (readings m) := by
  intro k field v operand
  have limits : 31 ≤ k ∧ k ≤ 111 := by
    simp only [hostPointerFields,List.mem_cons,List.not_mem_nil,or_false] at field
    omega
  let i : Fin 81 := ⟨k-31,by omega⟩
  have index : 31+i.val=k := by dsimp [i]; omega
  have ext := pins.extension i
  rw [Nat.add_assoc,index] at ext
  exact (congrArg Fin.val ext).trans (signed_host_pointer task old D origin edges cells raw team subtotalWidth
    fresh profile gates outputs width off ell i (index ▸ field) v (index ▸ operand) room fixed)

variable {a : CubeArena.Layout} {frame : ℕ} {before after : ℕ → ℕ}

/-- The eight host operands survive any memory pass preserving their actual addresses. -/
theorem HostPointers.transfer (p : HostPointers a frame before)
    (keep : ∀ k ∈ hostPointerFields, after (frame+k) = before (frame+k)) : HostPointers a frame after :=
  fun k hk v operand => (keep k hk).trans (p k hk v operand)

/-- The original signed pointers survive both actual public directory writers. -/
theorem HostPointers.after_directory (p : HostPointers a frame before)
    {controls R : ℕ} {axis : Fin (a.n+1)} {input : ℕ → ℕ}
    (entry : Evaluator.NativeEntry a frame controls axis R input before after)
    (low : frame+112 ≤ a.header.header) : HostPointers a frame after := by
  apply p.transfer
  intro k field
  simp only [hostPointerFields,List.mem_cons,List.not_mem_nil,or_false] at field
  exact entry.low _ (by omega)

/-- The native data writer changes the record count and output rows. Its real
shared-writer entry still contains the original signed host words. -/
theorem HostPointers.after_data {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {width R controls : ℕ} {axis : Fin (a.n+1)} {rr rt : Bank w} {initial last : Memory w}
    {es : List (TeamRAM.Event w)} {input : ℕ → ℕ}
    (p : HostPointers a (pub 0).val (readings initial))
    (W : Evaluator.WriterHistory a.n width pub mac rr initial es rt last)
    (entry : Evaluator.NativeEntry a (pub 0).val controls axis R input (readings initial) (readings W.dataInput))
    (ready : Evaluator.DataReady pub W.dataInput)
    (records : (DataWriter.layout (readings pub) (readings W.dataInput)).output = a.records)
    (low : (pub 0).val+112 ≤ a.header.header) : HostPointers a (pub 0).val (readings W.sharedInput) := by
  apply (p.after_directory entry low).transfer
  intro k field
  simp only [hostPointerFields,List.mem_cons,List.not_mem_nil,or_false] at field
  have before : (pub 0).val+k < a.records := by have := Evaluator.secondary_le_records a; omega
  apply congrArg Fin.val
  rw [W.dataImage ready,DataWriter.publish,Function.update_of_ne (by omega : (pub 0).val+k ≠ (pub 0).val+13),
    Packing.Directory.ISA.putWords_outside _ _ _ _ (.inl (records ▸ before))]

/-- The stored primary header pointer supplies both indirect operands at the native
host scatter, including the packet address at offset eight. -/
theorem host_header_reads {src final : ℕ → ℕ} {team axis : ℕ} {owner : Fin a.header.d → ℕ}
    {pub : Arg → ℕ} {rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ}
    (scanner : a.ScannerWords frame team axis owner pub src rows)
    (primary : ∀ k ∈ [61,63], final (frame+k)=src (frame+k))
    (secondary : ∀ k ∈ [7,8], final (a.header.header+k)=src (a.header.header+k)) :
    let l := HostScatter.Layout.fromFrame frame final
    l.packets = a.header.packetBase ∧ l.blocks = a.header.blocks ∧ l.bc = a.h*a.b := by
  have header := scanner.setup.header
  change src (pub 0+63)=a.header.header at header
  rw [scanner.frameBase] at header
  have width := scanner.setup.bc
  change src (pub 0+61)=a.h*a.b at width
  rw [scanner.frameBase] at width
  change final (final (frame+63)+8)=_ ∧ final (final (frame+63)+7)=_ ∧ final (frame+61)=_
  rw [primary 63 (by decide),header,secondary 8 (by decide),secondary 7 (by decide),primary 61 (by decide)]
  exact ⟨scanner.setup.bank,scanner.setup.blocks,width⟩

/-- The complete host metadata and both source bases, assembled from actual
static pointer words and indirect secondary-header readback. -/
theorem HostPointers.host_words (p : HostPointers a frame after)
    (dynamic : let l := HostScatter.Layout.fromFrame frame after
      l.packets = a.header.packetBase ∧ l.blocks = a.header.blocks ∧ l.bc = a.h*a.b) :
    HostWords a frame after ∧ (HostScatter.Layout.fromFrame frame after).packets = a.header.packetBase ∧
      (HostScatter.Layout.fromFrame frame after).singles = a.singleBank ∧
      (HostScatter.Layout.fromFrame frame after).selectorWidth = Tally.selectorWidth a.n a.K a.h :=
  ⟨⟨p 48 (by decide) _ rfl,p 56 (by decide) _ rfl,p 58 (by decide) _ rfl,p 72 (by decide) _ rfl,
      p 91 (by decide) _ rfl,dynamic.2.1,dynamic.2.2,p 93 (by decide) _ rfl⟩,
    dynamic.1,p 88 (by decide) _ rfl,p 94 (by decide) _ rfl⟩

end FiniteEvaluator.CubeAllocation

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator.CubeAllocation

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

/-- The actual returned owned-group memory has every static and indirect host
scatter operand. The native writes to the event and vertex counters lie outside
each required primary or secondary frame word. -/
theorem SharedWriters.owned_host_words (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q)
    (u : Fin (R+1)) (static : HostPointers ar g.frame (src u)) :
    let frame := readings (F.pub u) 0
    let mem := readings (F.output u)
    let l := HostScatter.Layout.fromFrame frame mem
    HostWords ar frame mem ∧ l.packets = ar.header.packetBase ∧ l.singles = ar.singleBank ∧
      l.selectorWidth = Tally.selectorWidth ar.n ar.K ar.h := by
  intro frame mem l
  have actual : frame = readings (H u).pub 0 := by dsimp only [frame]; rw [handoff.pub u]
  have base : g.frame = frame := (handoff.frame u).trans actual.symm
  have low := (handoff.room u).primary
  rw [←actual] at low
  have bounds := ar.writer_order
  have below : ar.header.header+13 ≤ ar.records := by omega
  have primary (k : ℕ) (endFrame : k < 112) (emit : k ≠ 13) (vertex : k ≠ 46) :
      mem (frame+k) = src u (frame+k) :=
    writer.owned_output_static symbols handoff receipt u _ (by omega) (.inl (by omega))
      (by rw [base]; omega) (by change frame+k ≠ frame+46; omega)
  rw [base] at static
  apply HostPointers.host_words
  · apply static.transfer
    intro k field
    simp only [hostPointerFields,List.mem_cons,List.not_mem_nil,or_false] at field
    exact primary k (by omega) (by omega) (by omega)
  · have scanner := handoff.source u
    rw [←actual] at scanner
    apply host_header_reads scanner
    · intro k field
      simp only [List.mem_cons,List.not_mem_nil,or_false] at field
      exact primary k (by omega) (by omega) (by omega)
    · intro k field
      simp only [List.mem_cons,List.not_mem_nil,or_false] at field
      exact writer.owned_output_static symbols handoff receipt u _ (by omega) (.inl (by omega))
        (by rw [base]; omega) (by change ar.header.header+k ≠ frame+46; omega)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterOwnedPaddingFrame.lean
section

/-! # Primary and secondary padding fields on the recovered native memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator Evaluator

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

open FiniteEvaluator.CubeAllocation

/-- On the actual owned return the primary pointers, chosen power and indirect
bank words decode to the allocated padding layout. The numerical header bounds
and every symbol owner follow from the same handoff. -/
theorem SharedWriters.owned_padding_frame (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q) (u : Fin (R+1))
    (pointers : HostPointers ar g.frame (src u))
    (width : readings (F.output u) (readings (F.pub u) 0+57) = ar.widthBase) :
    let frame := readings (F.pub u) 0
    let mem := readings (F.output u)
    Padding.Layout.fromFrame frame mem = (Padding.arenaPointers ar).layout frame u.val ar.header.packetBase
      decl.1 ar.header.d ar.header.blocks ar.b ar.h ar.K ar.s ∧
    Padding.HeaderFits w frame mem ∧ ∀ j : Fin ar.header.d, mem (ar.ownerBase+j.val) = (group j).val := by
  intro frame mem
  have actual : frame = readings (H u).pub 0 := congrFun (congrArg readings (handoff.pub u)) 0
  have base : g.frame = frame := (handoff.frame u).trans actual.symm
  have room := handoff.room u
  have scanner := handoff.source u
  rw [←actual] at room scanner
  have primary := room.primary
  obtain ⟨header,labels,groupLo,ownerEnd,pairEnd,hostEnd,recordsEnd,stop⟩ := ar.writer_order
  obtain ⟨_,_,_,_,_,_,powerLo,powerHi,groupHi,teamHi,_,_,_⟩ := ar.group_order
  have bound := room.stopFit
  have scalar (j : ℕ) (hj : j < 112) (h13 : j ≠ 13) (h46 : j ≠ 46) : mem (frame+j) = src u (frame+j) :=
    writer.owned_output_static symbols handoff receipt u _ (by omega) (.inl (by omega))
      (by rw [base]; omega) (by change frame+j ≠ frame+46; omega)
  have secondary (j : ℕ) (hj : j < 13) : mem (ar.header.header+j) = src u (ar.header.header+j) :=
    writer.owned_output_static symbols handoff receipt u _ (by omega) (.inl (by omega))
      (by rw [base]; omega) (by change ar.header.header+j ≠ frame+46; omega)
  have upper (x : ℕ) (lo : ar.publicBase ≤ x) (hi : x < ar.records) : mem x = src u x :=
    writer.owned_output_static symbols handoff receipt u x hi (.inr lo)
      (by rw [base]; omega) (by change x ≠ frame+46; omega)
  obtain ⟨host,packet,single,selector⟩ := writer.owned_host_words symbols handoff receipt u pointers
  have groupWord : mem (frame+59) = ar.header.d :=
    (scalar 59 (by decide) (by decide) (by decide)).trans (actual ▸ scanner.setup.d)
  have powWord : mem (frame+62) = ar.powerBase :=
    (scalar 62 (by decide) (by decide) (by decide)).trans (actual ▸ scanner.setup.power)
  have hdr : mem (frame+63) = ar.header.header :=
    (scalar 63 (by decide) (by decide) (by decide)).trans (actual ▸ scanner.setup.header)
  have ax := (secondary 5 (by decide)).trans scanner.chosen
  have idx := decl.1.isLt
  have pow := (upper (ar.powerBase+decl.1.val) (by omega) (by omega)).trans (scanner.setup.powers decl.1.val (by omega))
  have own := (scalar 77 (by decide) (by decide) (by decide)).trans scanner.ownersBase
  have site : mem frame = u.val := by simpa using (scalar 0 (by decide) (by decide) (by decide)).trans (by simpa using scanner.teamID)
  have alpha : mem (frame+56) = ar.alphabet := host.alphabet
  have pairs : mem (frame+91) = ar.pairDirectory := host.pairs
  have singleWord : mem (frame+88) = ar.singleBank := single
  have packetWord := (secondary 8 (by decide)).trans scanner.setup.bank
  have blocks := (secondary 7 (by decide)).trans scanner.setup.blocks
  have bc : mem (frame+61) = ar.h*ar.b := host.width
  have bw : mem (frame+93) = Tally.bankWidth ar.n ar.b ar.h ar.K ar.s := host.packetWidth
  have sw : mem (frame+94) = Tally.selectorWidth ar.n ar.K ar.h := selector
  have physical := Padding.physicalRoom_of_arena ar frame u.val decl.1 room.alphabet bound
  refine ⟨?_,⟨by omega,by rw [hdr]; omega,by rw [powWord,hdr,ax]; omega,by rw [alpha]; exact physical.pairs⟩,?_⟩
  · change mem (frame+57) = ar.widthBase at width
    dsimp only [Padding.Layout.fromFrame]
    rw [groupWord,alpha,powWord,hdr,ax,pow,own,width,pairs,singleWord,packetWord,blocks,bc,bw,sw,site]
    rfl
  · intro j
    have hj := j.isLt
    exact (upper _ (by omega) (by omega)).trans (scanner.owners j)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeReturnedHost.lean
section

/-! # The host cable scatter at an actual all-team owned return

The fetched signed scalar fields, reached group schedule, emitted
cell/pair directory, directed crossing ordinals and receiving banks all
refer to one chronology. Every execution of the host cable copy therefore
has its actual numerical and source-separation prerequisites at that memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator Evaluator
open BorderVNP.Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open NativeIntervals HostAddress VPVNP.MotifBase

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

variable {dim sites ports cellBits lenBits geometryBits J A geoOrigin m : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
variable (N : Network dim P bits) (cell : N.Site → Fin ar.cells) (aux : N.Site → ℕ)
variable (siteID : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin ar.cables) (portID : P ↪ Fin ports)
variable (geoFields : Fields sites ar.cables ports ar.cells cellBits lenBits geometryBits σ) {x : σ → Bool}
variable {old : Fin J → Fin sites} {live : Fin A → Fin ports}
variable (il : NativeIntervals.Layout) (previous dir : ℕ → ℕ) {ord : N.CrossingEdge cell ≃ Fin m}
variable {row : Fin m ↪o Fin il.count} {label : Fin ar.cells → Label (ar.n+1) ar.header.d} {hz : ar.header.d^(ar.n+1)=il.alphabet}
variable (rows : PhysicalRows N cell il previous ord row Fin.valEmbedding label (productCode ar.n ar.header.d il.alphabet hz))
variable (interval : il.Image previous il.count dir)
variable (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
  (crossWidth N cell ∘ ord.symm) u ≤ ar.header.blocks*(ar.h*ar.b))

include rows interval cap in
/-- The physical post-owned state satisfies the host program, including all
protected read addresses. The proof consumes the previously emitted geometry,
selected input labels and intervals, and the genuine native directory history. -/
theorem SharedWriters.returned_host_ready (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q) (u : Fin (R+1))
    {controls broadcast width : ℕ} {rr rt : Bank w} {initial last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory ar.n width (H u).pub (H u).macros rr initial es rt last)
    (ready : DataReady (H u).pub W.dataInput)
    (records : (DataWriter.layout (readings (H u).pub) (readings W.dataInput)).output=ar.records)
    (source : src u=readings W.sharedInput)
    (fit : il.Fits w previous) (fields : il.Fields previous) (atFrame : il.frame=readings (H u).pub 0)
    (space : HostScatter.CableColumns ar il.frame il previous) (widths : il.widths=ar.widthBase)
    (low : ∀ z<ar.publicBase, dir z=readings initial z)
    (entry : NativeEntry ar il.frame controls decl.1 R (LocalRow.powerHeaderImage ar broadcast dir) (readings initial) (readings W.dataInput))
    (fixed : CubeAllocation.HostPointers ar il.frame (readings initial))
    (rep : Represents N cell aux siteID edgeID portID geoFields x) (codes : ∀ c, (geoFields.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^geometryBits)
    (supplyRoom : ∀ c, suppliedSize N cell c ≤ ar.cellStride) {geometry : ℕ → ℕ}
    (header : Header il.frame geoOrigin ar.cables ar.cells J (readings initial)) (image : Image geoFields old live x geoOrigin geometry)
    (previousGeo : ∀ z, geoOrigin ≤ z → z<geoOrigin+5*ar.cables → readings initial z=geometry z)
    (start : il.frame+112 ≤ geoOrigin) (before : geoOrigin+5*ar.cables ≤ ar.header.header)
    (radix : 0 < ar.header.d) (chunk : 0 < ar.h*ar.b) (room : ar.stop < 2^w) :
    let frame := readings (F.pub u) 0
    let mem := readings (F.output u)
    CubeAllocation.HostRetention ar frame (readings initial) (readings W.dataInput) mem ∧
      CubeAllocation.HostReady ar frame mem w := by
  intro frame mem
  have base : frame=il.frame := (congrFun (congrArg readings (handoff.pub u)) 0).trans atFrame.symm
  have entry' := atFrame ▸ entry
  have keep := writer.owned_host_retention symbols handoff receipt u W ready records source _ entry'
  have input : CubeAllocation.HostPointers ar g.frame (src u) := by
    rw [source,handoff.frame u]
    exact (show CubeAllocation.HostPointers ar (readings (H u).pub 0) (readings initial) from atFrame ▸ fixed).after_data
      W entry' ready records (handoff.room u).primary
  obtain ⟨host,packet,single,_⟩ := writer.owned_host_words symbols handoff receipt u input
  have data := writer.owned_host_columns symbols handoff receipt u W ready records source il previous dir interval fit fields
    atFrame space widths low entry (fixed 91 (by decide) _ rfl) (fixed 93 (by decide) _ rfl) (fixed 94 (by decide) _ rfl)
  have atOutput : NativeEntry ar frame controls decl.1 R (LocalRow.powerHeaderImage ar broadcast dir) (readings initial) (readings W.dataInput) := by
    rwa [base]
  exact ⟨keep,CubeAllocation.host_ready_of_retention ar frame mem w N cell aux siteID edgeID portID geoFields data rows interval cap
    keep rep codes fieldRoom supplyRoom (base ▸ header) image previousGeo (base ▸ start) before host packet single radix chunk room decl.1 atOutput⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalBootChargeDomains.lean
section

/-! # Clocks and charged visits of one physical boot family -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine BorderVNP.Cube

variable {R r time width link inner n w : ℕ} {Edge : Type}
    {G : Wiring R r time width link inner n Edge}
    {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w}
    {args : Fin (R+1) → UnitAddresses} {pin : Fin width → Bool}
    (B : (x : {e // PositiveExterior G args pin w e}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
    {cn cb ch cK cs : ℕ} (id : TableEntry cn cb ch cK cs → ℕ)
    (cost : ScheduleClock.PhaseCharges)

/-- Every exterior with an attained tuple of positive prefixes obeys the
phase clock on this same family of booted original processors. -/
def SupportedBootClock : Prop :=
  ∀ x : {e // PositiveExterior G args pin w e ∧
      PinStart.preCallSupport (fun y u => (B y u).start) id e},
    let nodes := B ⟨x.val,x.property.1⟩
    PinStart.JointClock id (fun u => (nodes u).start) (fun u => (nodes u).used) cost

/-- The reader, argument and returning-call receipts at every team of each
actually attained prefix tuple. -/
def AllBootChargedVisits (task : SignedTaskArena.Layout) (A : StartupArena)
    (entryWords indexBits dim tallyWidth publicTicks localTicks finishTicks readerTicks : ℕ) : Prop :=
  ∀ (x : {e // PositiveExterior G args pin w e})
      (a : PinStart.JointPrefix id (fun v => (B x v).start)) (u : Fin (R+1)),
    PinStart.ChargedVisit id (fun v => (B x v).start) (fun v => (B x v).used)
      cost task A entryWords indexBits dim tallyWidth publicTicks localTicks finishTicks readerTicks a u

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalRoutedOriginalOwnerWords.lean
section

/-! # Original row ownership under a registered change of owner representation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments
open DiagonalTallyCellReports ReportDirectory

/-- The owner word read at every address is determined by its selector,
cell label and owner function. This also covers addresses outside the real
cells when the two routed assignments have differently typed payloads. -/
theorem routedOwnerWord_of_original {a : CubeArena.Layout} {R : ℕ}
    {packetOwner residentOwner :
      (Packet a.n a.header.d a.header.blocks → Selector a.n a.K a.h) → Fin a.header.d → Fin (R+1)}
    {packetLabel residentLabel : Fin a.cells → Label (a.n+1) a.header.d}
    {packet : NativeAssignments.Routed (b:=a.b) (s:=a.s) packetOwner}
    {resident : NativeAssignments.Routed (b:=a.b) (s:=a.s) residentOwner}
    (ownerNames : packetOwner=residentOwner) (labelNames : packetLabel=residentLabel)
    (selector : packet.1=resident.1) :
    routedOwnerWord a packetOwner packetLabel packet=routedOwnerWord a residentOwner residentLabel resident := by
  subst residentOwner
  subst residentLabel
  funext c
  unfold routedOwnerWord
  rw [selector]

/-- Original host observations on the installed owner-word array apply to
the same physical cells when the registered packet uses those owner words. -/
theorem hostedAtOwnerWords {cells sites team : ℕ} {chart : ReportLayout}
    {home : Fin sites → Fin cells} {bundle : Fin sites → ReportBundle}
    {packet resident bank supply width : ℕ → ℕ} {digits : ℕ → Fin chart.gadgets → Fin chart.countWidth → Bool}
    {outcome : Fin sites → Prop}
    (served : ∀ j, (∃ c ∈ sourceCells chart home bundle team resident bank supply width digits,
      c.number=(home j).val) → outcome j) (same : packet=resident) :
    ∀ j, (∃ c ∈ sourceCells chart home bundle team packet bank supply width digits,
      c.number=(home j).val) → outcome j := by
  subst packet
  exact served

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end
