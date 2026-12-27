-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.DiagonalReferenceDeclaredGroup
import OAI.Computability.BorderVNP.DiagonalNativeReaderOwned
import OAI.Computability.BorderVNP.FiniteEvaluatorPublicFiber
import OAI.Computability.BorderVNP.DiagonalLocalPacketFinish
import OAI.Computability.BorderVNP.DiagonalCalendarTaskRoom
import OAI.Computability.BorderVNP.PackedHistoryEvaluation
import OAI.Computability.BorderVNP.DiagonalRoutedOriginalOwnerWords
import OAI.Computability.BorderVNP.FragmentDirectoryReturn
import OAI.Computability.BorderVNP.PackedSparseArgumentControls
import OAI.Computability.BorderVNP.DiagonalReturnedVisitTail
import OAI.Computability.BorderVNP.DiagonalIssuedJointCharge
import OAI.Computability.BorderVNP.DiagonalHostReportRectangles
import OAI.Computability.BorderVNP.DiagonalSignedDictionaryRoom

set_option cleanup.letToHave false
set_option Elab.async true

-- OAI/Computability/BorderVNP/DiagonalReferenceReaderBanks.lean
section

/-! # Boot and tally fields on the selected reference-writer frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Tally SharedRows PackedHistoryCircuit
open TeamContraction.ProcessorSlots RoutingISA.SignedTaskArena CellMacro.Generator

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (wire : WireLayout (R+1) r link) (ar : CubeArena.Layout) (D : Packing.Directory.Layout)
    (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (decl : LengthDeclaration ar.n ar.header.d)
    (group : Fin ar.header.d → Fin (R+1)) (frame : ℕ) (header : List Bool)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)
local notation "PL" u => G.pinLayout u (ib u) (hb u) (sb u)

variable (pub : HeaderExterior wire header → Fin (R+1) → Arg → Word w) (mac : HeaderExterior wire header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior wire header → Fin (R+1) → Bank w) (mem : HeaderExterior wire header → Fin (R+1) → Memory w)
    (epoch : ∀ x u, Returns epochPlacement (pub x u) (mac x u) (reg x u) (mem x u))
    (published : ∀ x u, Returns Packing.Directory.ISA.program (pub x u) (mac x u)
      (epoch x u).val.2.1 (epoch x u).val.2.2)
    (endReg : HeaderExterior wire header → Fin (R+1) → Bank w) (out : HeaderExterior wire header → Fin (R+1) → Memory w)
    (events : HeaderExterior wire header → Fin (R+1) → List (TeamRAM.Event w))
    (W : ∀ x u, WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) (pub x u) (mac x u)
      (published x u).val.2.1 (published x u).val.2.2 (events x u) (endReg x u) (out x u))

variable (F : PreparationFrame G wire ar decl header pin pub mac reg mem)
  (chosen : PreparationFrame.WriterProjection G wire ar D pp lp owner decl group frame header pin guess dst ib hb sb
    pub mac reg mem epoch published endReg out events W F)

set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

/-- Independently recovered public returns in a native visit are the
very placement and publication used by the reference writer. This also
identifies the intermediate epoch memory, where the private placement
image is certified. -/
theorem pinned_publication_states {bank : Bank w} {m : Memory w} {p : Arg → Word w} {machines : TeamOpcode.Macros w 8}
    (e : Returns epochPlacement p machines bank m)
    (written : Returns Packing.Directory.ISA.program p machines e.val.2.1 e.val.2.2)
    {o clock : ℕ} {output : Fin o → ℕ} {trace : List (TeamRAM.Event w)} {after : Bank w}
    {fresh dest : ℕ} {geo : Memory w} (actual : GeometryReturn p machines bank m fresh dest clock output trace after geo)
    {placed publishedWords : Memory w} {mr fr : Bank w} {es fs : List (TeamRAM.Event w)}
    (slots : Runs p machines PrivatePlacement.program after geo es mr placed)
    (publish : Runs p machines Packing.Directory.ISA.program mr placed fs fr publishedWords) :
    e.val.2=(mr,placed) ∧ written.val.2=(fr,publishedWords) := by
  let recovered : Returns epochPlacement p machines bank m :=
    ⟨(trace++es,mr,placed),Runs.seq_iff.mpr ⟨_,_,trace,es,rfl,actual.run,slots⟩⟩
  have epochEq := SignedPrep.return_eq_of_empty p machines (show epochPlacement.nativeOnly=true by decide) recovered e
    (by change (trace++es).flatMap _=[]; simp [actual.effects.2.2,Pins.noChoices slots (by decide)])
  have during : e.val.2=(mr,placed) := congrArg (fun z => z.val.2) epochEq.symm
  have afterSlots : Runs p machines Packing.Directory.ISA.program e.val.2.1 e.val.2.2 fs fr publishedWords := by
    rw [during]
    exact publish
  let out : Returns Packing.Directory.ISA.program p machines e.val.2.1 e.val.2.2 := ⟨(fs,fr,publishedWords),afterSlots⟩
  have done := SignedPrep.return_eq_of_empty p machines (show Packing.Directory.ISA.program.nativeOnly=true by decide)
    out written (Pins.noChoices publish (by decide))
  exact ⟨during,congrArg (fun z => z.val.2) done.symm⟩

include chosen in
/-- The common frame's source on this actual exterior is the returning
writer's physical memory. Its private copy of the arbitrary claim and its
reader source are those of the very epoch and directory selected by the
reference constructor, with the original routed team's own substituted pin. -/
theorem PreparationFrame.WriterProjection.sourceBanks
    (x : HeaderExterior wire header) (u : Fin (R+1)) (A : StartupArena) (task : SignedTaskArena.Layout)
    (cubeLayout : task.cube=ar) {res side blocks hdrCap digits : ℕ}
    (fields : JointHeader.PositiveFields res side blocks hdrCap task.cube.teams task.dim digits)
    {gen : Fragment IO} (hardware : Fin (R+1) → Bank w) (args : Fin (R+1) → UnitAddresses)
    (B : BootedPinStart gen G (pub x) hardware args pin x.val u)
    (sub : Fin (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase).guessWidth → Bool)
    (memAt : mem x u=(B.pins sub).val.2.2)
    {entryWords count : ℕ} (packet : entryWords*w≤A.copied) (index : count≤A.count)
    (posI : (args u).ibase=A.ibase) (posH : (args u).hbase=A.hbase) (head : (pub x u 0).val=A.frame)
    (size : A.header=JointHeader.PositiveFields.width res side blocks hdrCap task.cube.teams task.dim digits)
    (seed : HeaderSeed task fields (pub x u) (rawAddress A res side blocks hdrCap) u.val B.memory)
    {o clock : ℕ} {output : Fin o → ℕ} {trace : List (TeamRAM.Event w)} {after : Bank w} {geo : Memory w}
    {fresh dest : ℕ} (actual : GeometryReturn (pub x u) (mac x u) (reg x u) (mem x u)
      fresh dest clock output trace after geo)
    (sourceRoom : A.next≤fresh) (outputRoom : A.next≤dest)
    {edgeCap cellCap gap : ℕ}
    (placement : (Packing.RoutingOutputs.privateLayout A.frame dest edgeCap cellCap D.entries D.description gap).Image
      (readings geo) D.entries (readings (epoch x u).val.2.2))
    (publishedAt : (published x u).val.2.2=Packing.Directory.ISA.publish (epoch x u).val.2.2 A.frame A.next (D.directory pp lp))
    (writer : ReturnedWriters ar D pp lp owner decl group (PL u) (W x u))
    (secondary : A.next ≤ ar.header.header) :
    F.source x u=readings (W x u).sharedInput ∧
      ReaderKept A entryWords count B.memory (B.pins sub).val.2.2 (W x u).sharedInput ∧
      HeaderSeed task fields (pub x u) (rawAddress A res side blocks hdrCap) u.val (W x u).sharedInput := by
  -- Read the preserved words of the scheduled geometry interpreter at its actual pin output.
  have resident (j : ℕ) (hj : j<A.next) : geo j=Pins.preparedMemory
      (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase) (Pins.extendGuess sub) B.memory
      (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase).count j := by
    rw [actual.preserved j (hj.trans_le sourceRoom),memAt,(B.outputs sub).2.2.2.2]
  have read := B.readerAfterProfile A entryWords count packet index posI posH sub geo B.memory B.out B.trace B.boot resident
  have claim := B.headerAfterProfile task A fields posI posH head size sub geo B.memory B.out B.trace B.boot resident seed
  have ready := read.directoryPublished (D.directory pp lp) placement outputRoom packet index
  have checked := HeaderSeed.directoryPublished fields claim head size (D.directory pp lp) placement outputRoom
  rw [←publishedAt] at ready checked
  refine ⟨chosen.image x u,ready.sharedInput ar (W x u) writer head secondary packet index,?_⟩
  subst ar
  exact HeaderSeed.sharedInput task A fields u.val head size (W x u) writer checked secondary

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReferenceOwnedSources.lean
section

/-! # The reference writer's reader and header on the reconstructed physical source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Scatter Scatter.Assignment SignedPrep TeamRows Tally
open DiagonalTallyPacketEmit CellMacro.Generator JointHeader ProcessorSlots SignedTaskArena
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

/-- On the canonical inverse of a declared route and its original report
tapes, read both protected snapshots on the very owned state that the
visits of the actual positive team return. The proof uses the recovered
selector of the concrete delivery, including when the following field
computation is zero. -/
theorem PreparationFrame.sourceEquiv_owned_banks
    (template : Frame) (slots : ℕ) {teams : Fin (R+1) → TeamHistory w}
    (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner F.origin F.stride
      teams (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u)))
    (writer : SharedWriters f F.rows (F.source z.1)) (rows : f.receivedRows F.rows F.group=(raw).val)
    (handoff : OwnedHandoff f F.rows (F.source z.1) sa.cube decl F.group template sa.id slots family)
    (observed : ∃ path, ObservedOwned sa.cube decl F.group family owners (f.receivedRows F.rows F.group) path)
    (A : StartupArena) {entries indices reserve axes groups cap digits : ℕ}
    (fields : PositiveFields reserve axes groups cap sa.cube.teams sa.dim digits)
    (u : Fin (R+1)) (prior boot pinMem : Memory w)
    (source : F.source z.1 u=readings prior)
    (keep : ReaderKept A entries indices boot pinMem prior)
    (seed : HeaderSeed sa fields (pub z.1 u) (rawAddress A reserve axes groups cap) u.val prior)
    (head : (pub z.1 u 0).val=A.frame) (placement : A.next ≤ sa.cube.header.header)
    (packet : entries*w ≤ A.copied) (index : indices ≤ A.count)
    (size : A.header=PositiveFields.width reserve axes groups cap sa.cube.teams sa.dim digits) :
    ReaderKept A entries indices boot pinMem (visited u).owned.val.2.2 ∧
      HeaderSeed sa fields (pub full.1 u) (rawAddress A reserve axes groups cap) u.val (visited u).owned.val.2.2 := by
  let seen (v : Symbols sa.cube.header.d → List Bool) := ∃ a, ObservedOwned sa.cube decl F.group family owners v a
  have exactReceipt := (B raw).observedReceipt physical ((congrArg seen rows).mp observed)
  simp only [Equiv.apply_symm_apply] at exactReceipt
  have actual : ObservedOwned sa.cube decl F.group family owners (f.receivedRows F.rows F.group) q.val.val :=
    (congrArg (fun v => ObservedOwned sa.cube decl F.group family owners v q.val.val) rows).mpr exactReceipt
  have first := writer.returned_reader sa (F.frame z.1) handoff actual u prior source keep head placement packet index
  have second := writer.returned_header_seed sa A fields (F.frame z.1) handoff actual u prior head size placement seed
    (fun j _ => congrFun source j)
  have matchHistory := F.sourceEquiv_owned_history fixed S B agree q reports
  let banks (a : TeamRows.Returns (Fin (R+1)) sa.cube w) := ReaderKept A entries indices boot pinMem (a.output u) ∧
    HeaderSeed sa fields (a.pub u) (rawAddress A reserve axes groups cap) u.val (a.output u)
  exact Eq.mpr (congrArg banks matchHistory) ⟨first,second⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalDeployedReaderHeader.lean
section

/-! # The actual deployed positive boot, live pins and arbitrary subtotal header -/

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

set_option maxHeartbeats 2600000 in
/-- Every positive boot of the deployed site has the true reader packet
and the exact transmitted subtotal on the very memory used to prepare
its pins. The caller can use its own independently enumerated boot on the
same exterior. All permitted pin guesses preserve that arbitrary claim. -/
theorem ChosenReader.deployed_boot_reader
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
    ∀ (pin : Fin indexWidth → Bool) (x : {z // PositiveExterior G args pin rw z}) (u : Fin (R+1))
      (B : BootedPinStart SparseExterior.driver G T.publicWords T.registers args pin x.val u),
      let args₀ := args u
      let F := G.processorFields u pin x.val args₀.ibase args₀.hbase args₀.starbase
      let head := observed L x.val fixed
      B.used ≤ T.limit.val ∧ BootHeaderState F (frame u) args₀.advice (payload u) (T.publicWords u) head B.out B.memory ∧
      JointImage dir first a (signedBootStripe first) geom [] (geometryBits u) strings u.val F ∧
      ∀ p : PositiveFields task.cube.header.profile task.cube.n task.cube.header.d task.cube.header.cap
        task.cube.teams task.dim rw, p.bits=head →
        HeaderSeed task p (T.publicWords u) signedRaw u.val B.memory ∧
        ∀ g : Fin (loc u).guessWidth → Bool, ReaderKept A₀ (6+3*reader.gates+query) indexWidth
          B.memory (B.pins g).val.2.2 (B.pins g).val.2.2 ∧
          HeaderSeed task p (T.publicWords u) signedRaw u.val (B.pins g).val.2.2 := by
  intro T G off args frame loc ready pin x u B args₀ F head
  obtain ⟨boot,good⟩ := reader.booted_positive_sites physical P ordinary fit (fun i => (places i).valuation)
    (fun i => (places i).entry) (fun i => (places i).totals) (fun i => extra i) L dir (signedBootStripe first)
    geom (fun _ => []) geometryBits strings SparseExterior.driver fixed pin regions copiesFit ceiling hw ready
  obtain ⟨paid,loaded,image⟩ := good x u
  have same := (boot x u).boot.unique_of_deterministic (by decide) B.boot
  have traceEq := same.1
  have saved := same.2.2
  have bank := same.2.1
  change BootHeaderState F (frame u) args₀.advice (payload u) (T.publicWords u) head (boot x u).out (boot x u).memory at loaded
  rw [bank,saved] at loaded
  refine ⟨?_,loaded,image,?_⟩
  · change traceCost B.trace+2 ≤ _
    rw [←traceEq]
    exact paid
  intro p actual
  have size : (A₀).header=PositiveFields.width task.cube.header.profile task.cube.n task.cube.header.d
      task.cube.header.cap task.cube.teams task.dim rw := by
    change L.header=_
    exact (observed_length L x.val fixed).symm.trans ((congrArg List.length actual).symm.trans p.bits_length)
  have positive : 0<L.header := by rw [show L.header=(A₀).header from rfl,size]; unfold PositiveFields.width; omega
  have literal : (payload u).extension = signedProfileExtension task (signedBudgetWords rw exteriorBudget) dir origin task.cube.cables task.cube.cells
      signedRaw u.val rw fresh reserve (Table.size t) o field geomOff stripeWidth := by
    apply ChosenReader.deployedFrozenSites_fields
  have seed := B.taskHeader task A₀ p (payload u) (signedBudgetWords rw exteriorBudget) dir origin task.cube.cables task.cube.cells
    fresh reserve (Table.size t) o field geomOff stripeWidth literal (by simpa only [actual] using loaded) rfl size teams secondary endFits
    teamFit le_rfl hw
  have bounds := reader.chosen_packet_pin_bounds physical P T fit (fun i => (places i).valuation)
    (fun i => (places i).entry) (fun i => (places i).totals) (fun i => extra i) L u positive copiesFit ceiling
  refine ⟨seed,fun g => ⟨B.readerAtPin A₀ _ _ bounds.2.2.2.2.2.2 rfl rfl g,?_⟩⟩
  rw [(B.outputs g).2.2.2.2]
  apply HeaderSeed.afterPins task A₀ p (pins := loc u) (Pins.extendGuess g) seed _ rfl rfl size
  let op := reader.siteOperandsWith physical P ordinary (fun i => ReaderPlacement.inArena A₀
    (places i).valuation (places i).entry (places i).totals (extra i)) fit L.header u
  have fitsAll := reader.arena_fitsWith physical P ordinary fit (fun i => (places i).valuation)
    (fun i => (places i).entry) (fun i => (places i).totals) (fun i => extra i) L u positive copiesFit ceiling
  exact op.frameBase_word ((ordinary).publicWords u) fitsAll.1

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalDeployedLeadClock.lean
section

/-! # The lead reader clock on the physically installed frozen signed tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins RoutingISA.Evaluator CompactMachine CellMacro.Generator JointHeader
open scoped Classical BigOperators

set_option maxRecDepth 6000
set_option maxHeartbeats 3500000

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


local_atom "held" => reader.deployedFrozenSites physical P S fit W pos sites edges ports
  copies bundles headerFactor L t task exteriorBudget
local_atom "off" => StartupArena.literal A₀/4
local_atom "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve t.size o field*rw) r
local notation3 (prettyPrint := false) "wordExt" u => Allocation.fields (pinned u) fresh reserve t.size o field off ell
local_atom "payloads" => fun _ : Fin (R+1) =>
  GeometryAdvice.serialized (GeometryAdvice.packet (w:=rw) fresh (Allocation.packed fresh reserve t.size o field rw) t
    (fun i => StartupArena.broadcastBase A₀+1+Fin.val i))
local_atom "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord) sites edges ports
  copies bundles (headerFactor*logWidth r (k+1))

/-- The actual ordinary operand bank in the signed frozen literal is the
startup allocator's unit, including its exact dense advice count. -/
theorem ChosenReader.deployed_publicOperands (u : Fin (R+1)) :
    let A := A₀
    let packet := reader.nativePacket (task.valuation rw) (task.entry rw query guesses reader.gates)
      A.ibase A.hbase task.tallyBits (wordExt u)
    (held).publicWords u=(A.operands u (adviceOffsetWith physical r 32 64 rw (k+1)) packet).bank
      ((ordinary).publicWords u) := by
  intro A packet
  let vals := fun _ : Fin (R+1) => task.valuation rw
  let entries := fun _ : Fin (R+1) => task.entry rw query guesses reader.gates
  let totals := fun _ : Fin (R+1) => task.tallyBits
  let extensions := fun v : Fin (R+1) => wordExt v
  exact congrArg (fun o : PacketOperands => o.bank ((ordinary).publicWords u))
    (reader.siteOperands_arenaWith physical P ordinary fit vals entries totals extensions L u)

/-- The chosen deployed literal bounds every returning lead reader before
any later machine acceptance is known. The local receipt can contain
arbitrary declared subtotals. -/
theorem ChosenReader.deployedLeadClock
    (fixed : Routing.Block (R+1))
    (regions : JointRoom dir first a (signedBootStripe first) (Allocation.stripe fresh reserve t.size o field off ell))
    (positive : 0 < L.header) (copiesFit : reader.packetBitCount ≤ r)
    (ceiling : (A₀).next < 2^rw) (hw : 0<rw) (teamFit : R+1<2^rw)
    (param : task.p.parameters=pairedTableParameters (k+1) s)
    (gadgets : Fintype.card (paid.Entry ⊕ ι)=task.p.report.gadgets) (teams : task.cube.teams=R+1)
    (position : (A₀).next ≤ task.cube.header.header) (endRoom : task.endAddress rw query guesses reader.gates < 2^rw) :
    let A := A₀
    let z := held
    let wire := wiringWith physical P z indexWidth link (k+1) ec fit
    let pack := fun v : Fin (R+1) => reader.nativePacket (task.valuation rw) (task.entry rw query guesses reader.gates)
      A.ibase A.hbase task.tallyBits (wordExt v)
    let off₀ := adviceOffsetWith physical r 32 64 rw (k+1)
    let args := fun v : Fin (R+1) => A.unitAddresses off₀ (pack v)
    let frame := fun u => wire.transferFrame u (args u).header (args u).dst
    let loc := fun u => wire.pinLayout u (args u).ibase (args u).hbase (args u).starbase
    (∀ u, packetUnitBudget (args u).advice.count rw (frame u) (loc u) ≤ z.limit.val) →
    ∀ (col : Fin indexWidth → Bool) (x : {e // PositiveExterior wire args col rw e})
      (B : BootedPinStart SparseExterior.driver wire z.publicWords z.registers args col x.val 0)
      (p : B.start.Prefix task.id),
      ReaderKept A (6+3*reader.gates+query) indexWidth B.memory (B.pins p.1).val.2.2 p.2.val.2.2 →
      let mac := install SparseExterior.driver (k+1) B.start.routines
      ∀ call : Returns callOwnedCells (z.publicWords 0) mac p.2.val.2.1 p.2.val.2.2,
      ∀ finish : Returns (finishExpansion signedOccurrences) (z.publicWords 0) mac call.val.2.1 call.val.2.2,
      ∀ {P₀ L₀ F H : ℕ},
        PinStart.PhysicalPost (teams:=R+1) (d:=pairedTableParameters (k+1) s+Fintype.card (paid.Entry ⊕ ι))
          (width:=rw) 0 task P₀ L₀ F H (z.publicWords 0) mac call.val.2.1 call.val.2.2 finish →
        ∀ ret : Returns leadEntry (z.publicWords 0) mac finish.val.2.1 finish.val.2.2, traceCost ret.val.1 ≤ 7+reader.charge := by
  intro A z wire pack off₀ args frame loc clock col x B p kept mac call finish P₀ L₀ F H post ret
  let edge : Routing.Block (R+1) := ⟨(⟨0,by have h := L.three; omega⟩,⟨1,by have h := L.three; omega⟩),Nat.zero_lt_one⟩
  have headerCap : L.header≤r*link := by have h := L.fits edge; omega
  have ready (u : Fin (R+1)) : (args u).Fitted wire u (pack u) (z.publicWords u) off₀ ∧
      packetUnitBudget (args u).advice.count rw (frame u) (loc u) ≤ z.limit.val := by
    refine ⟨?_,clock u⟩
    rw [show z.publicWords u=_ from reader.deployed_publicOperands physical P S fit W pos sites edges ports copies bundles headerFactor L t task exteriorBudget u]
    exact fitted_programArena physical P z fit L.header reader.packetBitCount u (pack u) ((ordinary).publicWords u)
      L.three positive headerCap (reader.packetAt_length (ReaderPlacement.inArena A (task.valuation rw)
        (task.entry rw query guesses reader.gates) task.tallyBits (wordExt u))).le copiesFit ceiling
  have loaded := (reader.deployed_boot_reader physical P S fit W pos sites edges ports copies bundles headerFactor L t task
    exteriorBudget fixed regions copiesFit ceiling hw teams teamFit position endRoom ready col x 0 B).2.1
  let values := fun _ : Fin (R+1) => task.valuation rw
  let starts := fun _ : Fin (R+1) => task.entry rw query guesses reader.gates
  let totals := fun _ : Fin (R+1) => task.tallyBits
  let extensions := fun u : Fin (R+1) => wordExt u
  let place := fun u : Fin (R+1) => ReaderPlacement.inArena A (values u) (starts u) (totals u) (extensions u)
  let ops := reader.siteOperandsWith physical P ordinary place fit L.header
  have geom := reader.chosen_packet_pin_bounds physical P z fit values starts totals extensions L 0 positive copiesFit ceiling
  have base := (ops 0).frameBase_word ((ordinary).publicWords 0)
    (reader.arena_fitsWith physical P ordinary fit values starts totals extensions L 0 positive copiesFit ceiling).1
  have receipt := SignedTaskArena.joint_ordinary S (fun _ => task) A (fun _ => origin) (fun _ => 0)
    (fun _ => query) (fun _ => guesses) (fun _ => reader.gates) ops dir first pack
    (signedBootStripe first) (Allocation.stripe fresh reserve t.size o field off ell) (fun _ => []) payloads strings 0
  have length : (pack 0).entry.length=6+3*reader.gates+query := DiagonalResidueRAM.payload_length ..
  exact B.supported_lead_ticks reader p task A param gadgets teams rw (extensions 0) (JointHeader.observed L x.val fixed) rfl rfl rfl base
    geom.1 geom.2.1 geom.2.2.1 geom.2.2.2.1 geom.2.2.2.2.1 position geom.2.2.2.2.2.1
    call finish post.receipt post.location post.retained loaded receipt.2.2.2.2.2
    (length.symm ▸ geom.2.2.2.2.2.2) endRoom (length.symm ▸ kept) ret


end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalDeployedLeadPacket.lean
section

/-! # The Fourier reader on the physically installed frozen signed tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins RoutingISA.Evaluator CompactMachine CellMacro.Generator JointHeader
open scoped Classical BigOperators

set_option maxRecDepth 6000
set_option maxHeartbeats 3500000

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


local_atom "held" => reader.deployedFrozenSites physical P S fit W pos sites edges ports
  copies bundles headerFactor L t task exteriorBudget
local_atom "off" => StartupArena.literal A₀/4
local_atom "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve t.size o field*rw) r
local notation3 (prettyPrint := false) "wordExt" u => Allocation.fields (pinned u) fresh reserve t.size o field off ell
local_atom "payloads" => fun _ : Fin (R+1) =>
  GeometryAdvice.serialized (GeometryAdvice.packet (w:=rw) fresh (Allocation.packed fresh reserve t.size o field rw) t
    (fun i => StartupArena.broadcastBase A₀+1+Fin.val i))
local_atom "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord) sites edges ports
  copies bundles (headerFactor*logWidth r (k+1))

/-- The actual frozen site and its real bootstrap certify the lead reader
on each returning supported prefix. The gate table, extension, guess and
input lengths are those of this very signed deployment. -/
noncomputable def ChosenReader.deployedLeadPacket
    (col : Fin indexWidth → Bool) (ext : Exterior R r link → Bool) (header : List Bool)
    (positive : 0 < L.header) (copiesFit : reader.packetBitCount ≤ r)
    (cap : TeamScales.width (k+1) (1/2) ≤ (held).burst.val) :
  let A := A₀
  let z := held
  let G := wiringWith physical P z indexWidth link (k+1) ec fit
  let pack := fun v : Fin (R+1) => reader.nativePacket (task.valuation rw) (task.entry rw query guesses reader.gates)
    A.ibase A.hbase task.tallyBits (wordExt v)
  let args := fun v : Fin (R+1) => A.unitAddresses (adviceOffsetWith physical r 32 64 rw (k+1)) (pack v)
  let f := G.transferFrame 0 L.header A.broadcastBase
  ∀ (B : BootedPinStart SparseExterior.driver G z.publicWords z.registers args col ext 0)
    (_ : BootHeaderState (G.processorFields 0 col ext A.ibase A.hbase (args 0).starbase) f (args 0).advice
      (pack 0) (z.publicWords 0) header B.out B.memory)
    (_ : A.next<2^rw) (_ : task.endAddress rw query guesses reader.gates<2^rw),
      reader.ProtectedReader task A G B z.limit.val z.burst.val cap := by
  intro A z G pack args f B boot ceiling endRoom
  exact reader.leadPacketAfterBoot physical P S fit L (fun _ => task) (fun _ => origin) (fun _ => 0)
          (fun u => wordExt u) dir (signedBootStripe first) (Allocation.stripe fresh reserve t.size o field off ell)
          (fun _ => []) payloads strings task.id SparseExterior.driver col ext header positive copiesFit
          z.limit.val z.burst.val cap B boot ceiling endRoom

/-- On the positive branch the reference data are recovered from the actual
common header. Supply the fitted meter for the deployed block and the
returned protected bank on the supported prefix. -/
noncomputable def ChosenReader.deployedLeadPacketAt
    (fixed : Routing.Block (R+1))
    (regions : JointRoom dir first a (signedBootStripe first) (Allocation.stripe fresh reserve t.size o field off ell))
    (three : 2<R+1) (positive : 0 < L.header) (headerCap : L.header≤r*link) (copiesFit : reader.packetBitCount ≤ r)
    (ceiling : (A₀).next < 2^rw) (hw : 0<rw) (teams : task.cube.teams=R+1) (teamFit : R+1<2^rw)
    (secondary : (A₀).next ≤ task.cube.header.header) (endRoom : task.endAddress rw query guesses reader.gates < 2^rw)
    (cap : TeamScales.width (k+1) (1/2) ≤ (held).burst.val) :
    let A := A₀
    let z := held
    let G := wiringWith physical P z indexWidth link (k+1) ec fit
    let pack := fun v : Fin (R+1) => reader.nativePacket (task.valuation rw) (task.entry rw query guesses reader.gates)
      A.ibase A.hbase task.tallyBits (wordExt v)
    let addr := adviceOffsetWith physical r 32 64 rw (k+1)
    let args := fun v : Fin (R+1) => A.unitAddresses addr (pack v)
    let frame := fun u => G.transferFrame u (args u).header (args u).dst
    let loc := fun u => G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
    (∀ u, packetUnitBudget (args u).advice.count rw (frame u) (loc u) ≤ z.limit.val) →
    ∀ (col : Fin indexWidth → Bool) (x : {e // PositiveExterior G args col rw e})
      (B : BootedPinStart SparseExterior.driver G z.publicWords z.registers args col x.val 0),
      reader.ProtectedReader task A G B z.limit.val z.burst.val cap := by
  intro A z G pack addr args frame loc clock col x B

  have ready (u : Fin (R+1)) : (args u).Fitted G u (pack u) (z.publicWords u) addr ∧
    packetUnitBudget (args u).advice.count rw (frame u) (loc u) ≤ z.limit.val :=
    ⟨by
      rw [show z.publicWords u=_ from reader.deployed_publicOperands physical P S fit W pos sites edges ports
        copies bundles headerFactor L t task exteriorBudget u]
      exact fitted_programArena physical P z fit L.header reader.packetBitCount u (pack u) ((ordinary).publicWords u)
        three positive headerCap (reader.packetAt_length (ReaderPlacement.inArena A (task.valuation rw)
          (task.entry rw query guesses reader.gates) task.tallyBits (wordExt u))).le copiesFit ceiling,clock u⟩
  have get := reader.deployed_boot_reader physical P S fit W pos sites edges ports copies bundles headerFactor L t task
      exteriorBudget fixed regions copiesFit ceiling hw teams teamFit secondary endRoom ready col x 0 B
  exact reader.deployedLeadPacket physical P S fit W pos sites edges ports copies bundles headerFactor L t task
        exteriorBudget col x.val (JointHeader.observed L x.val fixed) positive copiesFit cap B get.2.1 ceiling endRoom

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalDeployedJointClock.lean
section

/-! # The original supported native team clocks on the deployed signed site -/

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


open RoutingISA.Evaluator.ScheduleClock RoutingISA.SignedTaskArena CellMacro.Generator

/-- Every actual supported boot runs with the same length-only phase budget.
The local observations concern arbitrary pre-call prefixes and native finish
returns, before checking their signed reports. The lead reader is charged
from the actual installed chosen packet, and every nonlead reads its retained
team word and exits. -/
theorem ChosenReader.deployedFrozenSites_joint_clock (fixed : Routing.Block (R+1))
    (regions : JointRoom dir first a (signedBootStripe first) st) (copiesFit : reader.packetBitCount≤r)
    (memFit : (A₀).next<2^rw) (hw : 0<rw) (three : 2<R+1) (hdr : 0<L.header) (cap : L.header≤r*link)
    (clock : ∀ u, packetUnitBudget ((args) u).advice.count rw (frame u)
      ((sewn).pinLayout u ((args) u).ibase ((args) u).hbase ((args) u).starbase)≤S.limit.val)
    (param : task.p.parameters=pairedTableParameters (k+1) s)
    (gadgets : Fintype.card (paid.Entry ⊕ ι)=task.p.report.gadgets) (teams : task.cube.teams=R+1)
    (teamFit : R+1<2^rw) (position : (A₀).next≤task.cube.header.header)
    (endRoom : task.endAddress rw query guesses reader.gates < 2^rw)
    (rectangle : 512*((R+1)+1)*(pairedTableParameters (k+1) s+Fintype.card (paid.Entry ⊕ ι)+1)*(rw+1)+
      (7+reader.charge) ≤ r)
    (global localRoom routeK fixedTicks emitted visits : ℕ) :
    let chosen := reader.deployedFrozenSites_boots physical P S fit W pos sites edges ports copies bundles headerFactor L
      t task exteriorBudget fixed regions copiesFit memFit hw three hdr cap clock
    let cost := uniformWindows r (R+1) exteriorBudget global localRoom routeK fixedTicks emitted visits
    ∀ (pin : Fin indexWidth → Bool)
        (x : {z // PositiveExterior sewn args pin rw z ∧
          PinStart.preCallSupport (fun y u => (chosen.2.choose pin y u).start) task.id z}),
      let B := chosen.2.choose pin ⟨x.val,x.property.1⟩
      let U := fun u => (B u).start
      (∀ (a : PinStart.JointPrefix task.id U) u, let v := PinStart.visits task.id U (a u)
        (B u).used+traceCost ((B u).pins (a u).1).val.1+traceCost v.profile.val.1+traceCost v.routing.val.1 ≤
          cost.core+cost.before) →
      (∀ (a : PinStart.JointPrefix task.id U) u, let input := PinStart.afterRoute task.id U (a u)
        traceCost input.val.1+privateDirectoryTicks ((actual).publicWords u) input.val.2.2 ≤ cost.argumentsCalls) →
      (∀ (a : PinStart.JointPrefix task.id U) u, let p := a u
        let mac := install SparseExterior.driver (k+1) (U u).routines
        ReaderKept A₀ (6+3*reader.gates+query) indexWidth (B u).memory ((B u).pins p.1).val.2.2 p.2.val.2.2 ∧
        ∀ call : Returns callOwnedCells ((actual).publicWords u) mac p.2.val.2.1 p.2.val.2.2,
          ∀ z : Returns (finishExpansion signedOccurrences) ((actual).publicWords u) mac call.val.2.1 call.val.2.2,
            Nonempty (PinStart.PhysicalPost (teams:=R+1) (d:=pairedTableParameters (k+1) s+Fintype.card (paid.Entry ⊕ ι))
              (width:=rw) u task global localRoom emitted visits ((actual).publicWords u) mac call.val.2.1 call.val.2.2 z)) →
      PinStart.JointClock task.id U (fun u => (B u).used) cost := by
  intro chosen cost pin x B U early arguments post
  have base (u : Fin (R+1)) : ((actual).publicWords u 0).val=(A₀).frame :=
    (reader.siteOperandsWith physical P ordinary (fun v => loc v) fit L.header u).frameBase_word
      ((ordinary).publicWords u)
      (reader.arena_fitsWith physical P ordinary fit (fun v => (places v).valuation)
        (fun v => (places v).entry) (fun v => (places v).totals) (fun v => installed v) L u hdr copiesFit memFit).1
  refine PinStart.JointClock.ofPhysicalPost task.id U (fun u => (B u).used) (fun _ => task) (fun _ => A₀)
    r exteriorBudget global localRoom fixedTicks routeK emitted visits
    (pairedTableParameters (k+1) s+Fintype.card (paid.Entry ⊕ ι)) rw reader.charge early arguments
    (fun a u => (post a u).2) base (fun _ => position) ?_ rectangle ?_
  · intro a u p call
    rw [CellDispatch.memory_after_owned_calls call.property]
    exact ((post a u).1).teamAt (base u) (chosen.2.choose_spec pin ⟨x.val,x.property.1⟩ u).2.1.frame.pins
  · intro a p call z receipt ret
    exact reader.deployedLeadClock physical P S fit W pos sites edges ports copies bundles headerFactor L t task
      exteriorBudget fixed regions hdr copiesFit memFit hw teamFit param gadgets teams position endRoom clock
      pin ⟨x.val,x.property.1⟩ (B 0) (a 0) (post a 0).1 call z receipt ret


set_option maxRecDepth 7000 in
set_option maxHeartbeats 2400000 in
/-- The joint clock problem on the chosen all-pin boot. Keeping this type named
prevents the full physical history and evaluator from expanding during installation. -/
def ChosenReader.DeployedClockRequest (fixed : Routing.Block (R+1))
    (regions : JointRoom dir first a (signedBootStripe first) st) (copiesFit : reader.packetBitCount≤r)
    (memFit : (A₀).next<2^rw) (hw : 0<rw) (three : 2<R+1) (hdr : 0<L.header) (cap : L.header≤r*link)
    (clock : ∀ u, packetUnitBudget ((args) u).advice.count rw (frame u)
      ((sewn).pinLayout u ((args) u).ibase ((args) u).hbase ((args) u).starbase)≤S.limit.val)
    (global localRoom routeK fixedTicks emitted visits : ℕ) : Prop :=
    let chosen := reader.deployedFrozenSites_boots physical P S fit W pos sites edges ports copies bundles headerFactor L
      t task exteriorBudget fixed regions copiesFit memFit hw three hdr cap clock
    let cost := uniformWindows r (R+1) exteriorBudget global localRoom routeK fixedTicks emitted visits
    ∀ (pin : Fin indexWidth → Bool)
        (x : {z // PositiveExterior sewn args pin rw z ∧
          PinStart.preCallSupport (fun y u => (chosen.2.choose pin y u).start) task.id z}),
      let B := chosen.2.choose pin ⟨x.val,x.property.1⟩
      let U := fun u => (B u).start
      (∀ (a : PinStart.JointPrefix task.id U) u, let v := PinStart.visits task.id U (a u)
        (B u).used+traceCost ((B u).pins (a u).1).val.1+traceCost v.profile.val.1+traceCost v.routing.val.1 ≤
          cost.core+cost.before) →
      (∀ (a : PinStart.JointPrefix task.id U) u, let input := PinStart.afterRoute task.id U (a u)
        traceCost input.val.1+privateDirectoryTicks ((actual).publicWords u) input.val.2.2 ≤ cost.argumentsCalls) →
      (∀ (a : PinStart.JointPrefix task.id U) u, let p := a u
        let mac := install SparseExterior.driver (k+1) (U u).routines
        ReaderKept A₀ (6+3*reader.gates+query) indexWidth (B u).memory ((B u).pins p.1).val.2.2 p.2.val.2.2 ∧
        ∀ call : Returns callOwnedCells ((actual).publicWords u) mac p.2.val.2.1 p.2.val.2.2,
          ∀ z : Returns (finishExpansion signedOccurrences) ((actual).publicWords u) mac call.val.2.1 call.val.2.2,
            Nonempty (PinStart.PhysicalPost (teams:=R+1) (d:=pairedTableParameters (k+1) s+Fintype.card (paid.Entry ⊕ ι))
              (width:=rw) u task global localRoom emitted visits ((actual).publicWords u) mac call.val.2.1 call.val.2.2 z)) →
      PinStart.JointClock task.id U (fun u => (B u).used) cost

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2400000 in
/-- The original joint-clock proof with its full dependent output kept as
the named request until a concrete prefix is supplied. -/
theorem ChosenReader.deployedFrozenSites_clockRequest (fixed : Routing.Block (R+1))
    (regions : JointRoom dir first a (signedBootStripe first) st) (copiesFit : reader.packetBitCount≤r)
    (memFit : (A₀).next<2^rw) (hw : 0<rw) (three : 2<R+1) (hdr : 0<L.header) (cap : L.header≤r*link)
    (clock : ∀ u, packetUnitBudget ((args) u).advice.count rw (frame u)
      ((sewn).pinLayout u ((args) u).ibase ((args) u).hbase ((args) u).starbase)≤S.limit.val)
    (param : task.p.parameters=pairedTableParameters (k+1) s)
    (gadgets : Fintype.card (paid.Entry ⊕ ι)=task.p.report.gadgets) (teams : task.cube.teams=R+1)
    (teamFit : R+1<2^rw) (position : (A₀).next≤task.cube.header.header)
    (endRoom : task.endAddress rw query guesses reader.gates < 2^rw)
    (rectangle : 512*((R+1)+1)*(pairedTableParameters (k+1) s+Fintype.card (paid.Entry ⊕ ι)+1)*(rw+1)+
      (7+reader.charge) ≤ r)
    (global localRoom routeK fixedTicks emitted visits : ℕ) :
    reader.DeployedClockRequest physical P S fit W pos sites edges ports copies bundles headerFactor L
      t task exteriorBudget fixed regions copiesFit memFit hw three hdr cap clock global localRoom routeK fixedTicks emitted visits := by
  unfold DeployedClockRequest
  exact @ChosenReader.deployedFrozenSites_joint_clock K _ D m ι _ paid aux q k s ord C chart _ _
    R r rw pinWidth pc a link ec axes d reader physical P S fit gridOrder W pos ns ne np sites edges ports
    copies bundles headerFactor L reserve o field t task exteriorBudget fixed regions copiesFit memFit hw three hdr cap clock
    param gadgets teams teamFit position endRoom rectangle global localRoom routeK fixedTicks emitted visits

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalChargedDeployedBoot.lean
section

/-! # Charging all supported boots from the original bare visits -/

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


open RoutingISA.Evaluator.ScheduleClock RoutingISA.SignedTaskArena CellMacro.Generator

/-- Charge data on each tuple of reached original prefixes of the selected
boot. Local report proposals may take any of their physically attained values. -/
def ChosenReader.DeployedBareVisitCharges
    (fixed : Routing.Block (R+1))
    (regions : JointRoom dir first a (signedBootStripe first) st) (copiesFit : reader.packetBitCount≤r)
    (memFit : (A₀).next<2^rw) (hw : 0<rw) (three : 2<R+1) (hdr : 0<L.header) (cap : L.header≤r*link)
    (clock : ∀ u, packetUnitBudget ((args) u).advice.count rw (frame u)
      ((sewn).pinLayout u ((args) u).ibase ((args) u).hbase ((args) u).starbase)≤S.limit.val)
    (global localRoom routeK fixedTicks emitted visits : ℕ)
    (pin : Fin indexWidth → Bool) : Prop :=
  let chosen := reader.deployedFrozenSites_boots physical P S fit W pos sites edges ports copies bundles headerFactor L
    t task exteriorBudget fixed regions copiesFit memFit hw three hdr cap clock
  let B := chosen.2.choose pin
  let cost := uniformWindows r (R+1) exteriorBudget global localRoom routeK fixedTicks emitted visits
  BootedPinStart.AllBootChargedVisits B task.id cost task A₀ (6+3*reader.gates+query) indexWidth
    (pairedTableParameters (k+1) s+Fintype.card (paid.Entry ⊕ ι)) rw global localRoom emitted visits

/-- Each productive exterior at the fixed pin obeys the signed phase clock
on the same original per-team boot before any report consistency checks. -/
def ChosenReader.DeployedClockAtPin
    (fixed : Routing.Block (R+1))
    (regions : JointRoom dir first a (signedBootStripe first) st) (copiesFit : reader.packetBitCount≤r)
    (memFit : (A₀).next<2^rw) (hw : 0<rw) (three : 2<R+1) (hdr : 0<L.header) (cap : L.header≤r*link)
    (clock : ∀ u, packetUnitBudget ((args) u).advice.count rw (frame u)
      ((sewn).pinLayout u ((args) u).ibase ((args) u).hbase ((args) u).starbase)≤S.limit.val)
    (global localRoom routeK fixedTicks emitted visits : ℕ)
    (pin : Fin indexWidth → Bool) : Prop :=
  let chosen := reader.deployedFrozenSites_boots physical P S fit W pos sites edges ports copies bundles headerFactor L
    t task exteriorBudget fixed regions copiesFit memFit hw three hdr cap clock
  let B := chosen.2.choose pin
  let cost := uniformWindows r (R+1) exteriorBudget global localRoom routeK fixedTicks emitted visits
  BootedPinStart.SupportedBootClock B task.id cost

set_option cleanup.letToHave false in
set_option maxHeartbeats 1600000 in
/-- On the actual deployed geometry, the three bills consumed by the reader
come from one original charged visit of that team. -/
theorem ChosenReader.clockOfDeployedChargedVisits
    (fixed : Routing.Block (R+1))
    (regions : JointRoom dir first a (signedBootStripe first) st) (copiesFit : reader.packetBitCount≤r)
    (memFit : (A₀).next<2^rw) (hw : 0<rw) (three : 2<R+1) (hdr : 0<L.header) (cap : L.header≤r*link)
    (clock : ∀ u, packetUnitBudget ((args) u).advice.count rw (frame u)
      ((sewn).pinLayout u ((args) u).ibase ((args) u).hbase ((args) u).starbase)≤S.limit.val)
    (global localRoom routeK fixedTicks emitted visits : ℕ)
    (pin : Fin indexWidth → Bool)
    (request : reader.DeployedClockRequest physical P S fit W pos sites edges ports copies bundles headerFactor L
      t task exteriorBudget fixed regions copiesFit memFit hw three hdr cap clock global localRoom routeK fixedTicks emitted visits)
    (charges : reader.DeployedBareVisitCharges physical P S fit W pos sites edges ports copies bundles headerFactor L
      t task exteriorBudget fixed regions copiesFit memFit hw three hdr cap clock global localRoom routeK fixedTicks emitted visits pin) :
    reader.DeployedClockAtPin physical P S fit W pos sites edges ports copies bundles headerFactor L
      t task exteriorBudget fixed regions copiesFit memFit hw three hdr cap clock global localRoom routeK fixedTicks emitted visits pin := by
  intro x
  let positive : {e // PositiveExterior sewn args pin rw e} := ⟨x.val,x.property.1⟩
  exact request pin x (fun a u => (charges positive a u).1)
    (fun a u => (charges positive a u).2.1) (fun a u => (charges positive a u).2.2)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarProtectedLead.lean
section

/-! # The lead reader of the actual calendar deployment -/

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

open GeometryAdviceRate TeamContraction.JointHeader Cube.Physical


local_atom "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local_atom "qp" => Fintype.card (Board.Physical (pairedTableParameters (l+1) size₁)
  (budget₁+6) w₁ (paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width))
local_atom "gp" => Fintype.card (Guess (Fin (pairedTableParameters (l+1) size₁)) reader.gridRank
  (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))

/-- Any positive boot on the calendar's own signed deployment has a
protected lead reader at the selected live column. Its room and startup
clock come from the original grid and from the selected native finish
address bounds. -/
noncomputable def SignedCalendarAt.frozenProtectedLead
    {ctl fitReserve fitAxes fitGroups fitCap : ℕ}
    (address : (selectedTask).FinishAddresses initial₁ ctl fitReserve fitAxes fitGroups fitCap w₁ w₁ qp gp reader.gates)
    (teams : (selectedTask).cube.teams=R₁+1) :=
  let W := cal.frozenWitness
  let named := W.routedFine position
  let sites := (Fintype.equivFin named.Site).toEmbedding
  let edges := (Fintype.equivFin named.Edge).toEmbedding
  let ports := (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
  let P := (withStartup (signedBody (cube.cubeID paid))).program
  let blank := TimedProcessor.scaleData (signedProgram (cube.cubeID paid)).program (siteLibrary SparseExterior.driver)
    (fun _ : Fin 8 => some false) (geo₁) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => false) (fun _ _ _ => false)
  let checked := cal.frozenBootBounds grid qpos position chart reader chargeFit
  reader.deployedLeadPacketAt prog₁ P blank (geo₁).fits W position sites edges ports copies₁
    ((fan S)^T₁) header layout₁ ((located₁).raw.reserve ceiling₁) selectedTask (TeamScales.exterior ξ₁ r₁ (l+1))
    (cal.frozenRouteBlock chart reader chargeFit) checked.1 checked.2.2.2.2.1 checked.2.2.2.2.2.1
    checked.2.2.2.2.2.2.1 checked.2.1 checked.2.2.1 checked.2.2.2.1 teams (teams ▸ address.teamsFit)
    address.position address.endFit le_rfl (fun _ => cal.frozen_unit_clock chart reader chargeFit)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarJointClock.lean
section

/-! # Joint time of the original prefixes on the selected calendar -/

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

set_option maxRecDepth 7000
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 4500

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


local_atom "plan₁" => cal.seed.choose
local_atom "W₁" => cal.frozenWitness
local_atom "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local_atom "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local_atom "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local_atom "number₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local_atom "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local_atom "x₁" => fun _ : Unit => false


open RoutingISA.Evaluator RoutingISA.CompactMachine CellMacro.Generator TeamSite
local_atom "P₁" => (signedProgram (cube.cubeID paid)).program
local_atom "blank₁" => TimedProcessor.scaleData (P₁)
  (siteLibrary SparseExterior.driver) (fun _ : Fin 8 => some false) (geo₁)
  (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => false) (fun _ _ _ => false)
local_atom "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local_atom "table₁" => (located₁).raw.reserve ceiling₁
local_atom "hold₁" => cal.frozenRouteBlock chart reader chargeFit

private theorem startupTeams_le_next (arena : StartupArena) (processors : 0<arena.processors) (link : 0<arena.link) :
    arena.teams ≤ arena.next := by
  have h : arena.teams-1 ≤ arena.stride := (Nat.le_mul_of_pos_right _ link).trans (Nat.le_add_left _ _)
  have h' : arena.stride ≤ arena.frame := Nat.le_mul_of_pos_left _ processors
  have room : arena.frame+112 ≤ arena.next := by
    dsimp only [StartupArena.next, StartupArena.hbase, StartupArena.ibase, StartupArena.broadcastBase, StartupArena.dense]
    omega
  omega

local_atom "params₁" => pairedTableParameters (l+1) (size₁)
local_atom "scalars₁" => Fintype.card (paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
local_atom "public₁" => ⌈publicWork (cube.pred+1) scales.α (r₁) (l+1) (R₁+1)⌉₊
local_atom "local₁" => ⌈localWork (cube.pred+1) (E+2) scales.α (ξ₁) (r₁) (l+1) (R₁+1)⌉₊
local_atom "route₁" => 512*(cube.pred+1+BorderVNP.Cube.Tally.selectorWidth cube.pred cube.copies cube.h+1)
local_atom "fixed₁" => (CubeConstants.install (cube.cubeID paid)).slots
local_atom "argWidth" => BorderVNP.Cube.Tally.argumentWidth cube.pred cube.b cube.h cube.copies cube.width
local_atom "finish₁" => ScheduleClock.cubeCoefficient cube.pred cube.b cube.h cube.copies cube.width argWidth
local_atom "read₁" => BorderVNP.Cube.TeamRowClock.physicalCoefficient cube.pred cube.b cube.h cube.copies cube.width

include cal in
/-- The five windows use the actual team count and fit within the selected calendar clock. -/
theorem SignedCalendarAt.frozenPhaseCharges :
    scales.chosenSignedWindows cube E (l+1) r₁ =
      ScheduleClock.uniformWindows r₁ (R₁+1) outside₁ public₁ local₁ route₁ fixed₁ finish₁ read₁ ∧
      let c := scales.chosenSignedWindows cube E (l+1) r₁
      c.core+c.before+c.argumentsCalls+c.finish+c.reader ≤ TeamScales.ticks ξ₁ r₁ (l+1) := by
  refine ⟨?_,cal.time⟩
  unfold EpochScales.chosenSignedWindows EpochScales.signedWindows
  rw [(b.sizes (Nat.succ_pos l)).1]

/-- The five stage receipts are indexed by the actual calendar boot and the chosen
public clock. The name keeps the large original-site program shared. -/
noncomputable def SignedCalendarAt.FrozenJointClockRequest : Prop :=
  let bounds := cal.frozenBootBounds grid qpos position chart reader chargeFit
  let clock := cal.frozenSewnPacketClock grid qpos position chart reader chargeFit
  @ChosenReader.DeployedClockRequest F inferInstance D m
      (BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width) inferInstance
      paid (φ ∘ cube.table) q l size₁ ord common chart inferInstance inferInstance
      R₁ r₁ w₁ (budget₁+6) _ a₁ ℓ₁ ec₁ axes d₁ reader prog₁ P₁ blank₁ (geo₁).fits order₁ W₁ position
      (Fintype.card (((W₁).routedFine position).Site)) (Fintype.card (((W₁).routedFine position).Edge))
      (Fintype.card (Fin (r₁) × Fin (publicWidth (tape₁)))) sites₁ edges₁ ports₁
      copies₁ ((fan S)^T₁) header layout₁ cap₁ (located₁).outputs w₁ table₁ task₁ outside₁ hold₁
      bounds.1 bounds.2.1 bounds.2.2.1 bounds.2.2.2.1 bounds.2.2.2.2.1 bounds.2.2.2.2.2.1
      bounds.2.2.2.2.2.2.1 clock public₁ local₁ route₁ fixed₁ finish₁ read₁

attribute [local irreducible] ChosenReader.DeployedClockRequest

set_option cleanup.letToHave false in
/-- On each original joint prefix, the authenticated early, argument and
post-call receipts charge its actual windows. All addresses and fixed
resource bounds refer to the same calendar boot as the sparse continuation. -/
theorem SignedCalendarAt.frozenJointClock
    (rectangle : 512*((R₁+1)+1)*(params₁+scalars₁+1)*(w₁+1)+(7+reader.charge) ≤ r₁) :
    cal.FrozenJointClockRequest grid qpos position chart reader chargeFit := by
  unfold FrozenJointClockRequest
  let bounds := cal.frozenBootBounds grid qpos position chart reader chargeFit
  let room := cal.frozenTask_room grid qpos position chart reader chargeFit
  let clock := cal.frozenSewnPacketClock grid qpos position chart reader chargeFit
  have positiveCharge : 0 < 7+reader.charge :=
    (by decide : 0<7).trans_le (Nat.le_add_right _ _)
  have processors : 0<r₁ := positiveCharge.trans_le ((Nat.le_add_left _ _).trans rectangle)
  have teamFit : R₁+1<2^w₁ :=
    (startupTeams_le_next (initial₁) processors (grid.block_pos.trans_le (grid.block_le.trans_eq grid.link_eq))).trans_lt
      bounds.2.2.1
  have parCount : (task₁).p.parameters=params₁ := rfl
  have scalarCount : scalars₁=(task₁).p.report.gadgets := rfl
  have teamCount : (task₁).cube.teams=R₁+1 := rfl
  exact @ChosenReader.deployedFrozenSites_clockRequest F inferInstance D m
      (BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width) inferInstance
      paid (φ ∘ cube.table) q l size₁ ord common chart inferInstance inferInstance
      R₁ r₁ w₁ (budget₁+6) _ a₁ ℓ₁ ec₁ axes d₁ reader prog₁ P₁ blank₁ (geo₁).fits order₁ W₁ position
      (Fintype.card (((W₁).routedFine position).Site)) (Fintype.card (((W₁).routedFine position).Edge))
      (Fintype.card (Fin (r₁) × Fin (publicWidth (tape₁)))) sites₁ edges₁ ports₁
      copies₁ ((fan S)^T₁) header layout₁ cap₁ (located₁).outputs w₁ table₁ task₁ outside₁ hold₁
      bounds.1 bounds.2.1 bounds.2.2.1 bounds.2.2.2.1 bounds.2.2.2.2.1 bounds.2.2.2.2.2.1
      bounds.2.2.2.2.2.2.1 clock parCount scalarCount teamCount teamFit room.2.2.1 room.2.1 rectangle public₁ local₁ route₁ fixed₁ finish₁ read₁

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalRecoveredBootVisitCharges.lean
section

/-! # Measured native visits recovered on the original boot family -/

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

local_atom "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local_atom "U" => fun x u => (B x u).start
local_atom "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local_atom "active" => PinStart.preCallSupport U id
local_atom "ib" => fun u => (args u).ibase
local_atom "hb" => fun u => (args u).hbase
local_atom "sb" => fun u => (args u).starbase
local_atom "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local_atom "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

local_atom "Bare" =>
  ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id))
local_atom "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
local_atom "decode" => (decoder.bare Route Report routed).val



open RoutingISA.Evaluator.ScheduleClock RoutingISA.SignedTaskArena

variable (task : SignedTaskArena.Layout) (A : StartupArena) (cost : PhaseCharges)
    (entryWords indexBits tallyDim subt P L₀ F H : ℕ)
local notation3 (prettyPrint := false) "measuredAt(" z ")" =>
  ∀ u : Fin (R+1), PinStart.ChargedVisit id (U (z).1) (fun u => (B (z).1 u).used) cost task A entryWords
    indexBits tallyDim subt P L₀ F H (z).2 u

set_option cleanup.letToHave false in
set_option maxHeartbeats 1400000 in
include decoder in
/-- Inverting the actual finite preparation bijection transports every local
charge to the original bare prefix, preserving every team's reached memory. -/
theorem PreparedHistoryDecoder.chargedVisitsFromIssued
    (source : ∀ f : Issued, measuredAt(routedBareTuple routed f)) :
    AllBootChargedVisits B id cost task A entryWords indexBits tallyDim subt P L₀ F H := by
  intro x a u
  exact decoder.issuedNative routed (fun z : Bare => measuredAt(z)) source ⟨x,a⟩ u

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end
