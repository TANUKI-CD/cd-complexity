-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.FiniteEvaluatorSignedRouteInvalid
import OAI.Computability.BorderVNP.CubeRouteCompletedPreparation
import OAI.Computability.BorderVNP.CubeRouteScheduledGuard
import OAI.Computability.BorderVNP.DiagonalSignedDictionaryRoom
import OAI.Computability.BorderVNP.DiagonalLocalPacketFinish
import OAI.Computability.BorderVNP.DiagonalOwnedReportReconstruction
import OAI.Computability.BorderVNP.FiniteEvaluatorPublicFiber
import OAI.Computability.BorderVNP.FragmentDirectoryInputArena
import OAI.Computability.BorderVNP.CubeRouteCalibratedPinned
import OAI.Computability.BorderVNP.FiniteEvaluatorCubeHostFits
import OAI.Computability.BorderVNP.PackedHistoryRoutingControls
import OAI.Computability.BorderVNP.FiniteEvaluatorSignedPublicEntries
import OAI.Computability.BorderVNP.CubeRouteCalibratedTable
import OAI.Computability.BorderVNP.PackedReportPrivateWords
import OAI.Computability.BorderVNP.RoutingISASignedReaderSources

set_option Elab.async true

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/FiniteEvaluatorSharedCubeSource.lean
section

/-! # Finite-field cube operands at the real public writer and transmission

The checked group schedule and its two directory images locate every live
scanner word. The data writer preserves those words and publishes its own
count. The same history retains the field lookup pointers from the signed
reference packet, even when its common rows have yet to be validated.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube BorderVNP.Cube.Physical DiagonalTallyPacketEmit

/-- Public declaration, scanner and signed field operands at the input of
one team's common row writer, indexed by its true data record count. -/
structure SharedCubeWords (task : SignedTaskArena.Layout) {R : ℕ}
    (decl : LengthDeclaration task.cube.n task.cube.header.d) (group : Fin task.cube.header.d → Fin (R+1))
    (team : ℕ) (pub : Arg → ℕ) (src : ℕ → ℕ) (dataCount : ℕ) : Prop where
  symbols : SymbolFrame (task.cube.sharedRows (pub 0) decl.1.val dataCount) src task.cube.header.blocks
    task.cube.K task.cube.h decl group
  scanner : task.cube.ScannerWords (pub 0) team decl.1.val (fun x => (group x).val) pub src decl.2
  lookup : ∀ visits, LookupPointers (task.lookupFrame visits) task.after.ids (pub 0) src
  fields : ∀ f, CubeConstants.Fields
    (CubeConstants.inArena f task.cube.stop task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s)
    (pub 0) (CubeConstants.idBase task.cube.stop task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s) src

end TeamContraction

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally TeamContraction DiagonalTallyPacketEmit
open LocalRow PackedHistoryCircuit Transmission
open private public_image_word from OAI.Computability.BorderVNP.RoutingISAScheduleClockRawRows

variable {w R : ℕ} (task : SignedTaskArena.Layout) (old : Fin 81 → Word w) (D : Packing.Directory.Layout)
variable (origin edges cells raw team subtotal fresh profile gates outputs bits off ell : ℕ)
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r t : Bank w} {m mt : Memory w}
variable {es : List (TeamRAM.Event w)} {frame : BroadcastFrame} {copy : List Bool} {pins : Pins.Layout}
variable {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)}
variable (decl : LengthDeclaration task.cube.n task.cube.header.d) (group : Fin task.cube.header.d → Fin (R+1))
local_atom "width" => selectorWidth task.cube.n task.cube.K task.cube.h
local_atom "ext" => signedProfileExtension task old D origin edges cells raw team subtotal fresh profile gates outputs bits off ell

/-- The true writer history on the signed packet supplies the scanner words,
the reference symbol frame, and all four field installer pointers on the
same intermediate memory just after the data records were emitted. -/
theorem WriterHistory.shared_cube_words (history : WriterHistory task.cube.n width pub mac r m es t mt)
    (emitted : ReturnedWriters task.cube D pp lp owner decl group pins history)
    (boot : BootPins pub frame ext copy m) (space : task.after.packed ≤ 2^w)
    (primary : (pub 0).val+112 ≤ task.cube.header.header) (axes : task.cube.header.a=task.cube.n+1)
    (controls who : ℕ) (input : ℕ → ℕ) {ticks : ℕ} {pass : Prop}
    (certificate : TestRun pub mac (.block (beforeWriters task.cube.n width)) r m ticks pass
      (fun z => WriterSources task.cube (pub 0).val controls who R decl group (readings pub) input (readings m) z.mem w)) :
    SharedCubeWords task decl group who (readings pub) (readings history.sharedInput) (D.directory pp lp).length := by
  have ready := emitted.emission.demand.ready
  have records := emitted.emission.demand.records
  have pointers f visits := history.signed_lookup_fields task old D origin edges cells raw team subtotal fresh profile gates
    outputs bits off ell f visits boot space primary controls R decl.1 input _ certificate ready records
  refine ⟨?_,?_,fun visits => (pointers (task.lookupFrame visits) visits).1,fun f => (pointers f 0).2⟩
  · rw [history.dataImage ready]
    exact emitted.emission.symbols
  · obtain ⟨scheduled,cellImage,scanner,cell,pair⟩ := ((certificate.sound history.prefixRun).2).2
    rw [history.dataImage ready]
    apply scanner.transfer axes primary
    intro addr low other
    exact public_image_word task.cube (readings scheduled) pub (task.cube.cellWriter (pub 0).val controls decl.1)
      (task.cube.pairWriter (pub 0).val) _ cellImage history.dataInput cell pair rfl rfl records addr low other

end RoutingISA.Evaluator

namespace TeamContraction.SharedCubeSource

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing BorderVNP.Cube BorderVNP.Cube.Physical
open FiniteEvaluator DiagonalTallyPacketEmit
open private deck_room from OAI.Computability.BorderVNP.CubeRouteCompletedPreparation

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {delivery : ReturnedDelivery G pin ext wire D pp lp owner origin stride H pins} {F : Type*} [Fintype F]

/-- Assemble the source of the route inverse from the individual writer images,
the calibrated public transmission table and the single signed allocation. -/
noncomputable def ofWriterWords (task : SignedTaskArena.Layout) (decl : LengthDeclaration task.cube.n task.cube.header.d)
    (group : Fin task.cube.header.d → Fin (R+1)) (table : TableEntry task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s → F)
    (ids : task.id=CubeDeck.entry table) (src : Fin (R+1) → ℕ → ℕ) (anchor : Fin (R+1)) (frame dataCount : ℕ)
    (common : ∀ u, readings (H u).pub 0=frame)
    (tab : delivery.table=task.cube.table frame (dataCount+task.cube.header.d.choose 2))
    (room : ∀ u, task.cube.ReplayRoom w (readings (H u).pub 0))
    (wide : CubeDeck.minimumWidth F task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s ≤ w)
    (space : task.after.packed ≤ 2^w)
    (words : ∀ u, SharedCubeWords task decl group u.val (readings (H u).pub) (src u) dataCount) :
    SharedCubeSource delivery (task.cube.sharedRows frame decl.1.val dataCount) src task.cube decl group table := by
  have deck : CubeConstants.arenaEnd task.cube.stop task.id < 2^w := by
    simpa only [CubeConstants.arenaEnd,CubeConstants.ids,List.length_ofFn] using deck_room task space
  exact ⟨anchor,task.lookupFrame 0,dataCount+task.cube.header.d.choose 2,common anchor ▸ (words anchor).symbols,rfl,rfl,
    room,fun u => (common u).symm ▸ tab,fun u => (common u).symm,fun u => (words u).scanner,wide,
    ids ▸ deck,fun u => (words u).fields _⟩

end TeamContraction.SharedCubeSource

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedWriterDictionary.lean
section

/-! # The actual signed cube operand table at the end of a scheduled delivery -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube Physical DiagonalTallyPacketEmit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins}
    (tape : SignedTaskArena.Layout) (decl : LengthDeclaration tape.cube.n tape.cube.header.d)
    (group : Fin tape.cube.header.d → Fin (R+1)) (template : Frame) (frame dataCount : ℕ)
    {src : Fin (R+1) → ℕ → ℕ}
    (writer : SharedWriters f (tape.cube.sharedRows frame decl.1.val dataCount) src)

local_atom "pack" => CubeConstants.inArena template tape.cube.stop tape.cube.n tape.cube.b tape.cube.h tape.cube.K tape.cube.s
local_atom "ids" => CubeConstants.idBase tape.cube.stop tape.cube.n tape.cube.b tape.cube.h tape.cube.K tape.cube.s

include writer in
/-- The physical writer's actual scanner and source-frame readback supplies
the signed numeric dictionary on every replayed team. Both register files
and RAM used for the next owned traversal are the installer outputs. -/
theorem SharedWriters.signedInstallFromWriterWords
    (common : ∀ u, readings (H u).pub 0=frame) (tab : f.table=tape.cube.table frame (dataCount+tape.cube.header.d.choose 2))
    (space : tape.after.packed ≤ 2^w) (values : CubeConstants.valueBound tape.id < 2^w)
    (room : ∀ u, tape.cube.ReplayRoom w (readings (H u).pub 0))
    (words : ∀ u, SharedCubeWords tape decl group u.val (readings (H u).pub) (src u) dataCount) :
    ∃ installed : (u : Fin (R+1)) → Returns (CubeConstants.install tape.id) (H u).pub (H u).macros
      (H u).history.val.2.1 (H u).history.val.2.2,
      ∀ u, CubeConstants.Fits pack w (readings (H u).pub 0) ids tape.id ∧
        CubeConstants.Fields pack (readings (H u).pub 0) ids (readings (H u).history.val.2.2) ∧
        traceCost (installed u).val.1 ≤ (CubeConstants.install tape.id).slots ∧
        readings (installed u).val.2.2=CubeConstants.image pack ids tape.id (readings (H u).history.val.2.2) := by
  have bounds u := tape.signed_dictionary_addresses (room u).primary space
  have ownTable u : f.table=tape.cube.table (readings (H u).pub 0) (dataCount+tape.cube.header.d.choose 2) :=
    (common u).symm ▸ tab
  have data := writer.signedInstallOnRoute tape.cube template tape.id (dataCount+tape.cube.header.d.choose 2)
    ownTable (fun u => (words u).fields template) (fun u => (room u).primary) (fun u => (bounds u).1)
    (fun u => (common u).symm) (bounds 0).2 values
  let z u := (data u).2.2.choose
  exact ⟨z,fun u => ⟨(data u).1,(data u).2.1,(data u).2.2.choose_spec.1⟩⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedWriterOwnership.lean
section

/-! # The signed owned scanner chosen by the checked public declaration -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment DiagonalTallyPacketEmit
open private declaredTeam_eq from OAI.Computability.BorderVNP.CubeRouteCompletedPreparation
open FiniteEvaluator
open scoped BigOperators

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins}
    (task : SignedTaskArena.Layout) (decl : LengthDeclaration task.cube.n task.cube.header.d)
    {Cell Data : Type*} [Fintype Data] (label : Cell → Label (task.cube.n+1) task.cube.header.d)
    (recv : Data → Cell) (dataWidth : Data → ℕ)
    (group : Fin task.cube.header.d → Fin (R+1)) (template : Frame) (frame dataCount : ℕ)
    {src : Fin (R+1) → ℕ → ℕ} (writer : SharedWriters f (task.cube.sharedRows frame decl.1.val dataCount) src)

local_atom "ar" => task.cube
local_atom "g" => task.cube.sharedRows frame decl.1.val dataCount
local_atom "raw" => f.receivedRows g group
local_atom "own" => greedyOwner R task.cube.b task.cube.s label recv dataWidth
local_atom "total" => dataCount+task.cube.header.d.choose 2
local_atom "pub" => fun u : Fin (R+1) => (H u).pub
local_atom "mac" => fun u : Fin (R+1) => (H u).macros

set_option maxHeartbeats 1250000 in
include writer in
/-- Every physical return determines a distributed routed assignment and
every matching assignment runs on the same installed hardware. The receive
buffers, owned endpoints and selector observations refer to this scanner's
actual execution, before any report digits are sampled. -/
theorem SharedWriters.signedOwnedAtMinimum
    (common : ∀ u, readings (H u).pub 0=frame)
    (tab : f.table=(ar).table frame total) (space : task.after.packed ≤ 2^w)
    (values : CubeConstants.valueBound task.id < 2^w)
    (room : ∀ u, (ar).ReplayRoom w (readings (H u).pub 0))
    (words : ∀ u, SharedCubeWords task decl group u.val (readings (H u).pub) (src u) dataCount)
    (scheduled : group=declaredTeam ar decl label recv dataWidth R)
    (least : decl.1=firstMinimum (fun j => ∑ pair,decl.2 pair j))
    (copies : 1≤(ar).K) (labels : (ar).header.d^((ar).n+1)≤2^w)
    (packets : Physical.Owned.packetTrials (ar).n (ar).header.d (ar).header.blocks*((ar).h*(ar).s)<2^w) :
    ∃ installed : (u : Fin (R+1)) → Returns (CubeConstants.install task.id) (H u).pub (H u).macros
        (H u).history.val.2.1 (H u).history.val.2.2,
    let regs := fun u => (installed u).val.2.1
    let mem := fun u => (installed u).val.2.2
    ∃ E : OwnedRuns ar pub mac regs mem ≃ Matching ar own decl raw,
      ∀ z, let observed := ownedHistory ar pub mac regs mem z
        OwnedHandoff f g src ar decl group template task.id total observed ∧
          ObservedOwned ar decl group observed own raw (E z).val := by
  obtain ⟨installed,loaded⟩ := writer.signedInstallFromWriterWords task decl group template frame dataCount
    common tab space values room words
  refine ⟨installed,?_⟩
  intro regs mem
  have physical u : f.table=(ar).table (readings (H u).pub 0) total := (common u).symm ▸ tab
  have handoff (z : OwnedRuns ar pub mac regs mem) : OwnedHandoff f g src ar decl group template task.id total
      (ownedHistory ar pub mac regs mem z) :=
    ⟨fun _ => rfl,fun _ => rfl,rfl,rfl,room,physical,fun u => (common u).symm,fun u => (words u).scanner,
      fun u => (loaded u).1,fun u => (loaded u).2.1,fun u => ⟨_,(installed u).property⟩⟩
  have symbols : SymbolFrame g (src 0) (ar).header.blocks (ar).K (ar).h decl group := common 0 ▸ (words 0).symbols
  let E := writer.minimumOwnedEquiv ar decl label recv dataWidth group template task.id total scheduled symbols
    rfl rfl room physical (fun u => (common u).symm) (fun u => (words u).scanner)
    (fun u => (loaded u).1) (fun u => (loaded u).2.1) installed copies labels packets least
  refine ⟨E,fun z => ⟨handoff z,?_⟩⟩
  exact writer.minimumOwnedReceipt ar decl label recv dataWidth group template task.id total scheduled symbols
    rfl rfl room physical (fun u => (common u).symm) (fun u => (words u).scanner)
    (fun u => (loaded u).1) (fun u => (loaded u).2.1) installed copies labels packets least z

include writer in
/-- Join the physically reconstructed public rows and owned histories to
the actual four controls and their certified local report/argument
producers. The resulting builder has both the source's padding predicate
and its exact immutable per-team report files. -/
theorem SharedWriters.signedReportBuilder (reports : SourceReports ar own)
    (common : ∀ u, readings (H u).pub 0=frame)
    (tab : f.table=(ar).table frame total) (space : task.after.packed ≤ 2^w)
    (values : CubeConstants.valueBound task.id < 2^w)
    (room : ∀ u, (ar).ReplayRoom w (readings (H u).pub 0))
    (words : ∀ u, SharedCubeWords task decl group u.val (readings (H u).pub) (src u) dataCount)
    (scheduled : group=declaredTeam ar decl label recv dataWidth R)
    (least : decl.1=firstMinimum (fun j => ∑ pair,decl.2 pair j)) (copies : 1≤(ar).K)
    (afterOwned : ∀ (q : Matching ar own decl raw) (F : TeamRows.Returns (Fin (R+1)) ar w),
      OwnedHandoff f g src ar decl group template task.id total F →
      ObservedOwned ar decl group F own raw q.val →
      ∃ program : Fin (R+1) → OpenSuffix.Inputs,
        OpenSuffix.ControlFamily program F.pub F.macros F.finalRegs F.output (reports.pins q.val) ∧
          (reports.pins q.val → ∀ u, ∃ v : LocalReportData (F.pub u) (F.macros u) (F.finalRegs u) (F.output u),
            SameReportCells v.cells (reports.cells q.val u))) :
    ∃ B : DeliveredBuilder ar own decl raw task.id pub mac (fun u => (H u).history.val.2.1)
      (fun u => (H u).history.val.2.2), B.matchesSource reports ∧
      ∀ q : Matching ar own decl raw,
        let endRows := ownedHistory ar pub mac (fun u => (B.constants u).val.2.1) (fun u => (B.constants u).val.2.2)
          (B.owned.symm q)
        OwnedHandoff f g src ar decl group template task.id total endRows ∧
          ObservedOwned ar decl group endRows own raw q.val := by
  classical
  have scan := task.signed_owned_scan_words (room 0)
  obtain ⟨installed,E,attained⟩ := writer.signedOwnedAtMinimum task decl label recv dataWidth group template frame dataCount
    common tab space values room words scheduled least copies scan.1 scan.2
  let regs u := (installed u).val.2.1
  let mem u := (installed u).val.2.2
  let F := ownedHistory ar pub mac regs mem
  have reached (q : Matching ar own decl raw) :
      ObservedOwned ar decl group (F (E.symm q)) own raw q.val := by
    exact Eq.mp (congrArg (fun v => ObservedOwned ar decl group (F (E.symm q)) own raw v)
      (congrArg Subtype.val (E.apply_symm_apply q))) (attained (E.symm q)).2
  choose program control cells using fun q => afterOwned q (F (E.symm q)) (attained (E.symm q)).1 (reached q)
  let passes (q : Matching ar own decl raw) := reports.pins q.val
  choose row correct using fun (q : Subtype passes) u => cells q.val q.property u
  let B : DeliveredBuilder ar own decl raw task.id pub mac (fun u => (H u).history.val.2.1)
      (fun u => (H u).history.val.2.2) :=
    { constants := installed
      owned := E
      observes z := (Routed.realizes_iff own Fin.valEmbedding ((F z).layout ar Fin.valEmbedding decl)
        (fun _ => (ar).header.packetBase) (fun _ => (ar).singleBank) (fun _ => rfl) (fun _ => rfl)
        (E z).val ((F z).observed ar decl raw)).mp (attained z).2.observed
      pins := passes
      controlsAt := program
      paths := control
      localRows := row }
  exact ⟨B,⟨fun _ => Iff.rfl,correct⟩,fun q => ⟨(attained (E.symm q)).1,reached q⟩⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalObservedFrameBuilders.lean
section

/-! # Retaining the actual scanner observation of each selected builder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Physical.NativeAssignments TeamContraction

variable {R w : ℕ} {ar : CubeArena.Layout}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    {decl : LengthDeclaration ar.n ar.header.d} {raw : Symbols ar.header.d → List Bool}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {pub : Fin (R+1) → Arg → Word w}
    {mac : Fin (R+1) → TeamOpcode.Macros w 8} {b : Fin (R+1) → Bank w} {m : Fin (R+1) → Memory w}

/-- The actual all-team scanner runs in the builder's inverse on this routed
assignment, starting at its own installed dictionary. -/
noncomputable def DeliveredBuilder.ownedAt (B : DeliveredBuilder ar owners decl raw id pub mac b m)
    (q : Matching ar owners decl raw) : TeamRows.Returns (Fin (R+1)) ar w :=
  ownedHistory ar pub mac (fun u => (B.constants u).val.2.1) (fun u => (B.constants u).val.2.2) (B.owned.symm q)

end RoutingISA.Evaluator.SignedPrep

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment DiagonalTallyPacketEmit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    (F : PreparationFrame G L ar decl header pin pub mac reg mem)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (template : Frame) (count : ℕ)

/-- The selected scanner inverse has the returned delivery, pin substitutions
and observations on the very same hardware banks as the external route replay. -/
def PreparationFrame.ObservedBuilders (B : F.Builders fixed id owners) : Prop :=
  ∀ raw : SharedWords ar decl, let z := F.replay fixed raw
    ∃ (H : Fin (R+1) → TeamHistory w)
      (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner
        F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
      f.table=F.tab ∧ f.row=F.row ∧ SharedWriters f F.rows (F.source z.1) ∧
      (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) ∧
      (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
        (F.guess u) (H u).initial) ∧ f.receivedRows F.rows F.group=raw.val ∧
      ∀ q : Matching ar owners decl raw.val, let endRows := (B raw).ownedAt q
        OwnedHandoff f F.rows (F.source z.1) ar decl F.group template id count endRows ∧
          ObservedOwned ar decl F.group endRows owners raw.val q.val

private theorem transport_builder {raw raw' : Symbols ar.header.d → List Bool}
    {p p' : Fin (R+1) → Arg → Word w} {mac₀ mac₁ : Fin (R+1) → TeamOpcode.Macros w 8}
    {b b' : Fin (R+1) → Bank w} {m m' : Fin (R+1) → Memory w} (S : SourceReports ar owners)
    (handoff : TeamRows.Returns (Fin (R+1)) ar w → Prop) (group : Fin ar.header.d → Fin (R+1))
    (words : raw=raw') (pubs : p=p') (macros : mac₀=mac₁) (regs : b=b') (outputs : m=m')
    (B : DeliveredBuilder ar owners decl raw id p mac₀ b m) (agree : B.matchesSource S)
    (attained : ∀ q : Matching ar owners decl raw, handoff (B.ownedAt q) ∧
      ObservedOwned ar decl group (B.ownedAt q) owners raw q.val) :
    ∃ B' : DeliveredBuilder ar owners decl raw' id p' mac₁ b' m', B'.matchesSource S ∧
      ∀ q : Matching ar owners decl raw', handoff (B'.ownedAt q) ∧
        ObservedOwned ar decl group (B'.ownedAt q) owners raw' q.val := by
  subst raw'; subst p'; subst mac₁; subst b'; subst m'
  exact ⟨B,agree,attained⟩

set_option maxHeartbeats 1100000 in
/-- Choose the builder, mathematical row agreement and full observed owned
receipt together at each raw exterior. Reindexing the genuine return to
the replay preserves all three. -/
theorem PreparationFrame.observedBuildersOnReturned (S : SourceReports ar owners)
    (installAt : ∀ raw : SharedWords ar decl, let z := F.replay fixed raw
      ∀ (H : Fin (R+1) → TeamHistory w)
        (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner
          F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
        f.table=F.tab → f.row=F.row → SharedWriters f F.rows (F.source z.1) →
        (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) →
        (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
          (F.guess u) (H u).initial) → f.receivedRows F.rows F.group=raw.val →
        ∃ B : DeliveredBuilder ar owners decl (f.receivedRows F.rows F.group) id (fun u => (H u).pub)
          (fun u => (H u).macros) (fun u => (H u).history.val.2.1) (fun u => (H u).history.val.2.2),
          B.matchesSource S ∧ ∀ q : Matching ar owners decl (f.receivedRows F.rows F.group),
            OwnedHandoff f F.rows (F.source z.1) ar decl F.group template id count (B.ownedAt q) ∧
            ObservedOwned ar decl F.group (B.ownedAt q) owners (f.receivedRows F.rows F.group) q.val) :
    ∃ B : F.Builders fixed id owners, F.SourceAgreement fixed S B ∧ F.ObservedBuilders fixed id owners template count B := by
  classical
  let Candidate (raw : SharedWords ar decl) := DeliveredBuilder ar owners decl raw.val id
    (pub (F.replay fixed raw).1) (mac (F.replay fixed raw).1)
    (fun u => ((F.replay fixed raw).2 u).val.2.1) (fun u => ((F.replay fixed raw).2 u).val.2.2)
  have which (raw : SharedWords ar decl) : ∃ B : Candidate raw, B.matchesSource S ∧
      let z := F.replay fixed raw
      ∃ (H : Fin (R+1) → TeamHistory w)
        (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner
          F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
        f.table=F.tab ∧ f.row=F.row ∧ SharedWriters f F.rows (F.source z.1) ∧
        (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) ∧
        (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
          (F.guess u) (H u).initial) ∧ f.receivedRows F.rows F.group=raw.val ∧
        ∀ q : Matching ar owners decl raw.val, OwnedHandoff f F.rows (F.source z.1) ar decl F.group template id count
          (B.ownedAt q) ∧ ObservedOwned ar decl F.group (B.ownedAt q) owners raw.val q.val := by
    obtain ⟨H,f,ft,fr,writer,actual,pinned,read⟩ := F.replayDelivery fixed raw
    let z := F.replay fixed raw
    obtain ⟨B,source,seen⟩ := installAt raw H f ft fr writer actual pinned read
    obtain ⟨B',src,records⟩ := transport_builder id owners S
      (OwnedHandoff f F.rows (F.source z.1) ar decl F.group template id count) F.group read
      (funext fun u => (actual u).1) (funext fun u => (actual u).2.1)
      (funext fun u => congrArg Prod.fst (actual u).2.2) (funext fun u => congrArg Prod.snd (actual u).2.2) B source seen
    exact ⟨B',src,H,f,ft,fr,writer,actual,pinned,read,records⟩
  choose B source records using which
  exact ⟨B,⟨fun raw => (source raw).1,fun raw => (source raw).2⟩,records⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrameReportBuilders.lean
section

/-! # Signed report builders on the selected physical preparation frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment DiagonalTallyPacketEmit
open FiniteEvaluator
open scoped BigOperators

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} (task : SignedTaskArena.Layout)
    {decl : LengthDeclaration task.cube.n task.cube.header.d} (fixed : Block (R+1))
    {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    (F : PreparationFrame G L task.cube decl header pin pub mac reg mem)
    {Cell Data : Type*} [Fintype Data] (label : Cell → Label (task.cube.n+1) task.cube.header.d)
    (recv : Data → Cell) (amount : Data → ℕ) (template : Frame) (frame dataCount : ℕ)

local_atom "ar" => task.cube
local_atom "own" => greedyOwner R task.cube.b task.cube.s label recv amount
local_atom "total" => dataCount+task.cube.header.d.choose 2

/-- Physical controls and reports on every owned scan reached from the selected
frame. No return of the later cell evaluator appears among its inputs. -/
abbrev PreparationFrame.AfterOwned (S : SourceReports ar own) : Prop :=
  ∀ raw : SharedWords ar decl, let z := F.replay fixed raw
      ∀ (H : Fin (R+1) → TeamHistory w)
        (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner
          F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
        f.table=F.tab → f.row=F.row → SharedWriters f F.rows (F.source z.1) →
        (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) →
        (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
          (F.guess u) (H u).initial) → f.receivedRows F.rows F.group=raw.val →
        ∀ (q : Matching ar own decl (f.receivedRows F.rows F.group)) (endRows : TeamRows.Returns (Fin (R+1)) ar w),
          OwnedHandoff f F.rows (F.source z.1) ar decl F.group template task.id total endRows →
          ObservedOwned ar decl F.group endRows own (f.receivedRows F.rows F.group) q.val →
          ∃ program : Fin (R+1) → OpenSuffix.Inputs,
            OpenSuffix.ControlFamily program endRows.pub endRows.macros endRows.finalRegs endRows.output (S.pins q.val) ∧
            (S.pins q.val → ∀ u, ∃ v : LocalReportData (endRows.pub u) (endRows.macros u) (endRows.finalRegs u)
              (endRows.output u), SameReportCells v.cells (S.cells q.val u))

set_option maxHeartbeats 1400000 in
/-- The returned writers on every physical exterior determine their own signed
dictionary, owner scans and row choices. Only the four reached controls, the
local report setup and its actual sparse argument continuation are needed
after observing the owned scans. -/
theorem PreparationFrame.signedReportBuilders (S : SourceReports ar own)
    (rows : F.rows=(ar).sharedRows frame decl.1.val dataCount)
    (table : F.tab=(ar).table frame total) (common : ∀ x u,readings (pub x u) 0=frame)
    (space : task.after.packed≤2^w) (values : CubeConstants.valueBound task.id<2^w)
    (room : (ar).ReplayRoom w frame)
    (words : ∀ x u, SharedCubeWords task decl F.group u.val (readings (pub x u)) (F.source x u) dataCount)
    (scheduled : F.group=declaredTeam ar decl label recv amount R)
    (least : decl.1=firstMinimum (fun j => ∑ pair,decl.2 pair j)) (copies : 1≤(ar).K)
    (afterOwned : F.AfterOwned task fixed label recv amount template dataCount S) :
    ∃ B : F.Builders fixed task.id own, F.SourceAgreement fixed S B ∧
      F.ObservedBuilders fixed task.id own template total B := by
  apply F.observedBuildersOnReturned fixed task.id own template total S
  intro raw z H f ht hr writer actual pins received
  have commonAt (u : Fin (R+1)) : readings (H u).pub 0=frame := (actual u).1 ▸ common z.1 u
  have wordsAt (u : Fin (R+1)) : SharedCubeWords task decl F.group u.val (readings (H u).pub) (F.source z.1 u) dataCount :=
    (actual u).1 ▸ words z.1 u
  have continuation := afterOwned raw H f ht hr writer actual pins received
  rw [rows] at writer continuation ⊢
  exact writer.signedReportBuilder task decl label recv amount F.group template frame dataCount S commonAt
    (ht.trans table) space values (fun u => (commonAt u).symm ▸ room) wordsAt scheduled least copies continuation

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalAdmittedPinnedFrames.lean
section

/-! # Selecting one physical signed implementation for each admitted cube broadcast -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w reserve dim tally : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (live : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
    (hw : 0<w) (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (ar : CubeArena.Layout)
local_atom "cap" => declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s
variable (width : L.header=PositiveFields.width reserve ar.n ar.header.d
      (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s) (R+1) dim tally)
    {gen : Fragment IO}
    (U : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w)
    (ib hb sb : Fin (R+1) → ℕ)
    (pinWidth : ∀ x u, (U x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (S : SourceReports ar owners) (rawPin : Fin d → Bool)
    (profile : Fin reserve → Bool) (claim : Fin ((R+1)*dim*tally) → Bool)

local_atom "Fields" => PositiveFields reserve ar.n ar.header.d cap (R+1) dim tally
local notation3 (prettyPrint := false) "p(" c ")" => (⟨profile,c,claim⟩ : Fields)
local_atom "head" => fun c : RawBroadcast ar => (p(c)).bits
local_atom "headers" => positiveExteriorFieldsEquiv G args live L fixed hw size base fit width
/-- The native pin return and its public/macro inputs on a variable wire
allocation. The admitted wire reads the same public header as the decoder. -/
noncomputable abbrev pinnedBroadcastFrame (c : RawBroadcast ar) (wire : WireLayout (R+1) r link)
    (same : wire.header=L.header) :=
  let back := (HeaderExterior.changeLayout L wire same (p(c)).bits).symm
  let key := fun x : HeaderExterior wire (p(c)).bits => (headers).symm ⟨p(c),back x⟩
  let pins := fun x u => (U (key x) u).pins
    ((Equiv.arrowCongr (finCongr (pinWidth (key x) u).symm) (Equiv.refl Bool)) ((G.jointGuess ib hb sb).symm rawPin u))
  PreparationFrame G wire ar (decodedBroadcast ar c) (p(c)).bits live (fun x u => (U (key x) u).pub)
    (fun x u => CompactMachine.install gen n (U (key x) u).routines) (fun x u => (pins x u).val.2.1)
    (fun x u => (pins x u).val.2.2)

local notation3 (prettyPrint := false) "PF(" c "," wire "," same ")" =>
  pinnedBroadcastFrame G args live L fixed hw size base fit ar width U ib hb sb pinWidth rawPin profile claim c wire same
variable (allowed : RawBroadcast ar → Prop) (template : DiagonalTallyPacketEmit.Frame) (entries : ℕ)

/-- The wires, complete writer frames and observed builders of the very same
physical implementation, indexed by the parsed cube bits. -/
structure AdmittedPinnedFrames where
  /-- Header and relay lengths for this physical broadcast. -/
  wire : RawBroadcast ar → WireLayout (R+1) r link
  /-- All relay layouts use the original header length. -/
  extent : ∀ c, (wire c).header=L.header
  /-- The actual native preparation on each admitted declaration. -/
  frame : ∀ (c : CheckedBroadcast ar), allowed c.val → PF(c.val,wire c.val,extent c.val)
  /-- The installed per-exterior owner and report programs of that preparation. -/
  builder : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frame c a).Builders fixed id owners
  /-- Source rows and endpoint tests of the selected builder. -/
  source : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frame c a).SourceAgreement fixed S (builder c a)
  /-- The selected inverse retains its actual routing and ownership scans. -/
  observed : ∀ (c : CheckedBroadcast ar) (a : allowed c.val),
    (frame c a).ObservedBuilders fixed id owners template entries (builder c a)

set_option maxHeartbeats 900000 in
/-- Choose each admitted frame together with its observed scanner inverse.
A malformed or over-capacity declaration only needs a wire with the parser's
header extent, since a prepared execution at those bits is impossible. -/
theorem admittedPinnedFrames_nonempty
    (real : ∀ c : CheckedBroadcast ar, allowed c.val →
      ∃ (wire : WireLayout (R+1) r link) (same : wire.header=L.header) (F : PF(c.val,wire,same))
        (B : F.Builders fixed id owners), F.SourceAgreement fixed S B ∧ F.ObservedBuilders fixed id owners template entries B) :
    Nonempty (AdmittedPinnedFrames G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners S
      rawPin profile claim allowed template entries) := by
  classical
  have selectWire (c : RawBroadcast ar) : ∃ (wire : WireLayout (R+1) r link) (same : wire.header=L.header),
      LocalRow.declarationInRange c → allowed c →
      ∃ (F : PF(c,wire,same)) (B : F.Builders fixed id owners),
        F.SourceAgreement fixed S B ∧ F.ObservedBuilders fixed id owners template entries B := by
    by_cases h : LocalRow.declarationInRange c ∧ allowed c
    · obtain ⟨wire,same,F,B,agree,seen⟩ := real ⟨c,h.1⟩ h.2
      exact ⟨wire,same,fun _ _ => ⟨F,B,agree,seen⟩⟩
    · exact ⟨L,rfl,fun range admitted => (h ⟨range,admitted⟩).elim⟩
  choose wire same build using selectWire
  choose F B agree seen using fun (c : CheckedBroadcast ar) (a : allowed c.val) => build c.val c.property a
  exact ⟨⟨wire,same,F,B,agree,seen⟩⟩

set_option maxHeartbeats 1200000 in
/-- Select all eligible broadcasts together with any additional physical
readback of their actual frame and builder. The frame used by the weighted
inverse remains the one used for the native return and its terminating
clock at every raw word. -/
theorem admittedPinnedFrames_with
    (Q : ∀ (c : CheckedBroadcast ar) (_ : allowed c.val) (wire : WireLayout (R+1) r link)
      (same : wire.header=L.header) (F : PF(c.val,wire,same)), F.Builders fixed id owners → Prop)
    (real : ∀ (c : CheckedBroadcast ar) (a : allowed c.val),
      ∃ (wire : WireLayout (R+1) r link) (same : wire.header=L.header) (F : PF(c.val,wire,same))
        (B : F.Builders fixed id owners), F.SourceAgreement fixed S B ∧ F.ObservedBuilders fixed id owners template entries B ∧
        Q c a wire same F B) :
    ∃ chosen : AdmittedPinnedFrames G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners S
      rawPin profile claim allowed template entries,
      ∀ (c : CheckedBroadcast ar) (a : allowed c.val),
        Q c a (chosen.wire c.val) (chosen.extent c.val) (chosen.frame c a) (chosen.builder c a) := by
  classical
  have selectWire (c : RawBroadcast ar) : ∃ (wire : WireLayout (R+1) r link) (same : wire.header=L.header),
      ∀ (ok : LocalRow.declarationInRange c) (a : allowed c), ∃ (F : PF(c,wire,same)) (B : F.Builders fixed id owners),
        F.SourceAgreement fixed S B ∧ F.ObservedBuilders fixed id owners template entries B ∧ Q ⟨c,ok⟩ a wire same F B := by
    by_cases e : LocalRow.declarationInRange c ∧ allowed c
    · obtain ⟨wire,same,F,B,agree,seen,held⟩ := real ⟨c,e.1⟩ e.2
      exact ⟨wire,same,fun _ _ => ⟨F,B,agree,seen,held⟩⟩
    · exact ⟨L,rfl,fun ok a => (e ⟨ok,a⟩).elim⟩
  choose wire same build using selectWire
  choose F B agree seen held using fun (c : CheckedBroadcast ar) (a : allowed c.val) => build c.val c.property a
  exact ⟨⟨wire,same,F,B,agree,seen⟩,held⟩

local notation3 (prettyPrint := false) "runs(" c ")" => ((ext : HeaderExterior L (p(c)).bits) ×
  pinnedPreps G args live U ib hb sb pinWidth id ((headers).symm ⟨p(c),ext⟩) rawPin)

variable (candidates : AdmittedPinnedFrames G args live L fixed hw size base fit ar width U ib hb sb pinWidth
    id owners S rawPin profile claim allowed template entries)

set_option maxHeartbeats 750000 in
/-- The actual joint prepared inputs at the fixed raw pin, profile and claim
are in bijection with the padded routed assignments and their private reports.
The scanner receipts of this very equivalence are retained by the candidate. -/
noncomputable def AdmittedPinnedFrames.preparations
    (checked : ∀ c, runs(c) → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners, allowed (routeBroadcast ar owners q).val) :
    (Σ c : RawBroadcast ar, runs(c)) ≃ Σ q : {v : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners // S.pins v},
      S.actual q.val :=
  routedPinnedPreparations G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners S rawPin
    profile claim candidates.wire candidates.extent allowed checked honest candidates.frame candidates.builder candidates.source

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedPrepWriterFrame.lean
section

/-! # The signed preparation frame on the actual four published routing stages -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally TeamContraction
open private groups_deterministic from OAI.Computability.BorderVNP.FragmentDirectoryInputArena
open private schedule_native from OAI.Computability.BorderVNP.FragmentDirectoryInputArena

variable {n K h w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s t : Bank w} {m mt : Memory w}
    (epoch : Returns epochPlacement pub mac s m)
    (directory : Returns Packing.Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2)
    {es : List (TeamRAM.Event w)}
    (W : WriterHistory n (selectorWidth n K h) pub mac directory.val.2.1 directory.val.2.2 es t mt)

/-- The signed pre-route return on the chronological public stages. -/
def returnedSchedule : Returns (schedule n K h) pub mac s m :=
  ⟨(epoch.val.1++(directory.val.1++es),t,mt),epoch.property.seq (directory.property.seq W.runs)⟩

/-- Each deterministic writer introduces zero choices; the entire schedule
shares the actual silent epoch's choice stream. -/
theorem returnedSchedule_empty (empty : epoch.val.1.flatMap TeamRAM.Event.choices=[]) :
    (returnedSchedule epoch directory W).val.1.flatMap TeamRAM.Event.choices=[] := by
  have data := Pins.noChoices directory.property (by decide)
  have groups := Pins.noChoices W.runs (groups_deterministic ..)
  simp only [returnedSchedule,List.flatMap_append,empty,data,groups,List.append_nil]

include W in
/-- Every returning history of the schedule has the exact measured sum of
the genuine epoch, publication and group-writer charges. -/
theorem returnedSchedule_cost (empty : epoch.val.1.flatMap TeamRAM.Event.choices=[])
    (p : Returns (schedule n K h) pub mac s m) :
    traceCost p.val.1=traceCost epoch.val.1+traceCost directory.val.1+traceCost es := by
  have same := return_eq_of_empty pub mac (schedule_native ..) (returnedSchedule epoch directory W) p
    (returnedSchedule_empty epoch directory W empty)
  rw [←same]
  change traceCost (epoch.val.1++(directory.val.1++es))=_
  rw [Transmission.cost_append,Transmission.cost_append,Nat.add_assoc]

end RoutingISA.Evaluator.SignedPrep

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Tally SharedRows PackedHistoryCircuit
open private groups_deterministic from OAI.Computability.BorderVNP.FragmentDirectoryInputArena

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (wire : WireLayout (R+1) r link) (ar : CubeArena.Layout) (D : Packing.Directory.Layout)
    (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (decl : LengthDeclaration ar.n ar.header.d)
    (group : Fin ar.header.d → Fin (R+1)) (frame : ℕ) (header : List Bool) (len : header.length=wire.header)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)
local_atom "X" => HeaderExterior wire header
local_atom "entries" => List.length (D.directory pp lp)
local_atom "rows" => ar.sharedRows frame (Fin.val (Prod.fst decl)) entries
local_atom "tab" => ar.table frame (entries+ar.header.d.choose 2)
local_atom "row" => RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h decl group
local notation "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "BF" u => G.transferFrame u wire.header (dst u)

variable (pub : HeaderExterior wire header → Fin (R+1) → Arg → Word w) (mac : HeaderExterior wire header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior wire header → Fin (R+1) → Bank w) (mem : HeaderExterior wire header → Fin (R+1) → Memory w)
    (epoch : ∀ x u, Returns epochPlacement (pub x u) (mac x u) (reg x u) (mem x u))
    (published : ∀ x u, Returns Packing.Directory.ISA.program (pub x u) (mac x u)
      (epoch x u).val.2.1 (epoch x u).val.2.2)
    (endReg : HeaderExterior wire header → Fin (R+1) → Bank w) (out : HeaderExterior wire header → Fin (R+1) → Memory w)
    (events : HeaderExterior wire header → Fin (R+1) → List (TeamRAM.Event w))
    (W : ∀ x u, WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) (pub x u) (mac x u)
      (published x u).val.2.1 (published x u).val.2.2 (events x u) (endReg x u) (out x u))

/-- Transport the per-exterior native guard's calibrated wire layout to the
fixed physical one. Equality of the common header length and the two matrix
indices is sufficient because the relay order is fixed by the team count. -/
noncomputable def PreparationFrame.ofPinnedWriters
    (empty : ∀ x u, (epoch x u).val.1.flatMap TeamRAM.Event.choices=[])
    (teams : R+1=ar.teams) (widths : wire.width=tableWidth tab row teams)
    (copied : ∀ x : X, ReturnedHeaders G pin x.val wire w)
    (calibrated : ∀ x : X, ∃ v : WireLayout (R+1) r link, v.header=header.length ∧
      v.width=tableWidth tab row teams ∧
      SharedRoutePrepared G pin x.val v D pp lp owner ar.cellBank ar.cellStride tab row
        (pub x) (out x) dst ib hb sb guess ∧
      ∀ u, (rows).Emitted (readings (W x u).sharedInput) (readings (out x u)) ∧
        (rows).Fits w (readings (W x u).sharedInput) ∧
        SymbolFrame rows (readings (W x u).sharedInput) ar.header.blocks ar.K ar.h decl group) :
    PreparationFrame G wire ar decl header pin pub mac reg mem := by
  let start (x : X) (u : Fin (R+1)) := SignedPrep.returnedSchedule (epoch x u) (published x u) (W x u)
  have actual (x : X) : SharedRoutePrepared G pin x.val wire D pp lp owner ar.cellBank ar.cellStride tab row
      (pub x) (out x) dst ib hb sb guess ∧
      ∀ u, (rows).Emitted (readings (W x u).sharedInput) (readings (out x u)) ∧
        (rows).Fits w (readings (W x u).sharedInput) ∧
        SymbolFrame rows (readings (W x u).sharedInput) ar.header.blocks ar.K ar.h decl group := by
    obtain ⟨v,head,wid,ready,read⟩ := calibrated x
    have same := Routing.WireLayout.eq_of_fields v wire (head.trans len) (wid.trans widths.symm)
    exact ⟨same ▸ ready,read⟩
  let x₀ : X := ⟨JointHeader.exterior wire header len (fun _ _ _ => false),
    observed_exterior wire header len (fun _ _ _ => false)⟩
  exact ⟨len,tab,row,D,pp,lp,owner,ar.cellBank,ar.cellStride,dst,ib,hb,sb,guess,rows,
    fun x u => readings (W x u).sharedInput,group,0,start,
    fun x u => SignedPrep.returnedSchedule_empty (epoch x u) (published x u) (W x u) (empty x u),
    fun x => (actual x).1,copied,fun x u => ((actual x).2 u).1,fun x u => ((actual x).2 u).2.1,
    rfl,rfl,rfl,(((actual x₀).2 0).2.1).viewsFit,fun x => ((actual x).2 0).2.2⟩

set_option maxHeartbeats 1400000 in
/-- The actual epoch, directory publisher, and group scheduler produce every return
of the frame. At each exterior the shared table keeps its own untouched input words.
The logical demand rows and group owners agree across all exteriors. -/
noncomputable def PreparationFrame.ofCompleteWriters
    (empty : ∀ x u, (epoch x u).val.1.flatMap TeamRAM.Event.choices=[])
    (done : ∀ x u, ReturnedWriters ar D pp lp owner decl group (PL u) (W x u))
    (teams : R+1=ar.teams) (enough : 2<ar.teams) (widths : wire.width=tableWidth tab row teams)
    (space : entries+ar.header.d.choose 2 ≤ ar.maxRows) (arena : ar.stop < 2^w) (rowFit : (tab).RowsFit w row)
    (links : ∀ u v z, wire.header+legLoad enough ((tab).widthMatrix row) v z +
      legLoad enough ((tab).widthMatrix row) z v ≤ (BF u).capacity)
    (low : frame+112 ≤ ar.header.header) (base : ∀ x u, (pub x u 0).val=frame)
    (pointers : ∀ x u, TablePointers tab (readings (published x u).val.2.2))
    (sources : ∀ (x : X) u, ProfileRouteInputs (G.processorFields u pin x.val (ib u) (hb u) (sb u))
      (BF u) (pub x u) (guess u) (published x u).val.2.2)
    (inputRoom : ∀ (x : X) u, (G.processorFields u pin x.val (ib u) (hb u) (sb u)).header.length ≤ frame)
    (subRoom : ∀ u, frame+13 < ib u ∧ ib u+(PL u).count ≤ ar.header.header)
    (frameFit : ∀ x u, (BF u).Fits w (pub x u 0).val)
    {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (key : I ↪ ℕ) (bits : I → ℕ)
    (placement : Packing.Directory.BankPlacement D pp lp I cell key bits) (bounds : D.DestinationBounds)
    (slabs : ∀ c, Packing.Directory.DataSlabs.size cell bits c ≤ ar.cellStride)
    (processors : D.processors=r) (literal : D.literal=G.program.length+t)
    (copied : ∀ x : X, ReturnedHeaders G pin x.val wire w) :
    PreparationFrame G wire ar decl header pin pub mac reg mem := by
  apply PreparationFrame.ofPinnedWriters G wire ar D pp lp owner decl group frame header len pin guess dst ib hb sb
    pub mac reg mem epoch published endReg out events W empty teams widths copied
  intro x
  have actual := SharedRoutePrepared.of_complete_schedules (wire := wire) (W x) (done x)
    teams enough widths space arena rowFit links low (base x) (pointers x) (sources x) (inputRoom x)
    subRoom (frameFit x) cell key bits placement bounds slabs processors literal
  exact ⟨wire,len.symm,widths,actual.1,fun u => (actual.2 u).2⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorDeclarationReturn.lean
section

/-! # Reading the declaration used by the finite field evaluator's route inverse

An actual return of the powers, static initializer, declaration parser and
first-minimum guard supplies the intermediate registers, row words and pointer
bounds for recovering the later all-team owned assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.DeclarationReturn

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open RoutingISA RoutingISA.CubeHeaderInstall RoutingISA.LocalRow TeamContraction.JointHeader

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
variable (r : Bank w) (m : Memory w) (a : CubeArena.Layout) (saved : ℕ)
variable (geometry : List Bool) (claims : List (List Bool)) (pad : ℕ)
variable (word : Broadcast a.n a.header.d a.header.cap)

local_atom "width" => selectorWidth (CubeArena.Layout.n a) (CubeArena.Layout.K a) (CubeArena.Layout.h a)
local_atom "raw" => padded (TeamContraction.JointHeader.spelling (geometry++DeclarationBits.spelling word) claims) pad
local_atom "dyn" => Inputs.decoder (CubeArena.Layout.header a) saved

/-- Construct the declaration recovery inputs from the physical compact stream,
the addressed pre-boot frame, and the actual powered decoder and minimum returns.
The coordinate and dense rows in the conclusion are the words from that stream. -/
theorem ofPublicBoot
    (loaded : a.header.Loaded (readings pub) (readings m)) (profile : a.header.profile=geometry.length)
    (bc : frameField (readings pub) (readings m) 61=a.h*a.b) (powers : frameField (readings pub) (readings m) 62=a.powerBase)
    (start : frameField (readings pub) (readings m) 25=saved) (copied : FlatAt m saved raw)
    (extent : saved+(raw).length ≤ a.header.header) (room : a.ReplayRoom w (readings pub 0))
    (run : Evaluator.Returns (.seq (publicBoot a.n width) CubeLengths.minimum) pub mac r m) :
    ∃ valid : declarationInRange word, Nonempty (DeclarationReturn
      (⟨⟨readCode (a.n+1) word.1,valid.1⟩,fun pair j => readCode (a.header.cap+1) (word.2 pair j)⟩ :
        LengthDeclaration a.n a.header.d) pub mac) := by
  obtain ⟨out,after,es,fs,_,boot,minimum⟩ := Runs.seq_iff.mp run.property
  obtain ⟨t,mt,gs,hs,_,pow,prepared⟩ := Runs.seq_iff.mp boot
  obtain ⟨u,mu,ds,js,_,installed,decoded⟩ := Runs.seq_iff.mp prepared
  let frame := readings pub 0
  have fit := staticFits_of_arena a w frame room.primary room.alphabet room.positive room.stopFit
  have decoderFit := decoderFits_of_copy a.header w a.n width frame saved geometry claims pad word
    room.axes profile extent fit
  have ⟨_,labelFit⟩ := bootScalars_of_arena a w room.alphabet (Nat.pos_of_mul_pos_right room.payload) room.stopFit
  have sumRoom := columnSum_room a w room.stopFit
  have ⟨valid,image⟩ := (publicBoot_run pub mac r m a saved geometry claims pad word loaded room.axes profile bc powers
    start copied room.primary extent room.alphabet room.stopFit labelFit fit decoderFit sumRoom).sound boot
  have rows : DecodedRows a (readings pub) saved word (readings m) (.ofWords out after) := image
  have fields := rows.minimumLayout a (readings pub) saved word (readings m) _ room.axes
  change CubeLengths.layout (readings pub) (readings after) = _ at fields
  obtain ⟨bank,sep,top⟩ := arenaExtents a
  have headLow : a.header.header+13 ≤ a.header.packetBase := by unfold Inputs.packetBase; omega
  have low := room.primary
  have high := room.stopFit
  change a.packetEnd+8+a.h ≤ a.powerBase at sep
  have powImage : readings mt=CubePowers.image a.header.d a.powerBase (a.n+1) (readings m) :=
    (((CubePowers.install_run pub mac r m a.header.d (a.n+1) a.powerBase loaded.d (loaded.a.trans room.axes)
      powers room.alphabet (by omega) (by omega) labelFit).asTest (by decide)).sound pow).2
  have same (j : ℕ) (hj : j<112) : frameField (readings pub) (readings mt) j = frameField (readings pub) (readings m) j := by
    rw [powImage]
    simp [frameField,CubePowers.image,show ¬ a.powerBase ≤ readings pub 0+j by omega]
  have source : a.header.Loaded (readings pub) (readings mt) :=
    ⟨(same 63 (by decide)).trans loaded.header,(same 59 (by decide)).trans loaded.d,
     (same 60 (by decide)).trans loaded.a,(same 109 (by decide)).trans loaded.blocks,
     (same 110 (by decide)).trans loaded.profile,(same 111 (by decide)).trans loaded.cap⟩
  have static : readings mu=a.header.image a.n width (readings mt) :=
    (((install_run pub mac t mt a.header source fit).asTest (install_deterministic ..)).sound installed).2
  have atFrame : HeaderDecode.AtFrame dyn (readings pub) (readings mu) :=
    static ▸ a.header.decoder_at a.n width saved (readings pub) (readings mt) source ((same 25 (by decide)).trans start) low
  have packet : a.header.header+13+2*a.header.entries+a.header.a < 2^w := fit.bank
  have sizes : CubeLengths.Fits w (readings pub) (readings after) := by
    refine ⟨by omega,?_,?_,?_,?_⟩
    · rw [show frameField (readings pub) (readings after) 63=a.header.header from rows.2.1.header]
      omega
    · rw [fields]; dsimp only; omega
    · rw [fields]; dsimp only; omega
    · rw [fields]; dsimp only; have := room.axes; omega
  refine ⟨valid,⟨⟨dyn,u,mu,⟨⟨js,out,after⟩,decoded⟩,⟨⟨fs,run.val.2⟩,minimum⟩,decoderFit,atFrame,by omega,?_,?_,?_,
    sumRoom,rfl,room.axes,sizes,congrArg CubeLengths.Layout.claimed fields,congrArg CubeLengths.Layout.totals fields,
    (congrArg CubeLengths.Layout.coordinates fields).trans room.axes.symm,congrArg CubeLengths.Layout.chosen fields,
    rows.2.2.2.2.2.1⟩⟩⟩
  · change a.header.header+12 < _; omega
  · exact packet.le
  · left
    change a.header.header+13+a.header.entries+a.header.entries ≤ a.header.header+13+2*a.header.entries
    omega


/-- At the genuine public writer entry, the physical joint pins and common
header copy supply the declaration checks for any returning schedule. The
label and interval passes retain the copy and primary operands before the
three powered decoder passes and first-minimum guard execute. -/
theorem ofWriterHistory
    (f : RoutingISA.BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell : ℕ)
    (pins : BootPins pub f (jointFields (a.extension old) fresh geometry.length gates outputs bitWidth off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) raw m)
    (shape : a.header=geometryInputs fresh geometry.length gates outputs bitWidth w a.header.d a.n a.header.blocks a.b a.h a.s)
    (extent : f.dst+(raw).length ≤ a.header.header) (room : a.ReplayRoom w (readings pub 0))
    (labelsFit : LabelPrefixFits (pub 0).val w (readings m))
    {es : List (TeamRAM.Event w)} {out : Bank w} {after : Memory w}
    (history : Evaluator.WriterHistory a.n width pub mac r m es out after) :
    ∃ valid : declarationInRange word, Nonempty (DeclarationReturn
      (⟨⟨readCode (a.n+1) word.1,valid.1⟩,fun pair j => readCode (a.header.cap+1) (word.2 pair j)⟩ :
        LengthDeclaration a.n a.header.d) pub mac) := by
  obtain ⟨s₁,m₁,_,_,_,labels,rest⟩ := Runs.seq_iff.mp history.prefixRun
  obtain ⟨s₂,m₂,_,_,_,intervals,rest⟩ := Runs.seq_iff.mp rest
  obtain ⟨_,_,_,_,_,powers,rest⟩ := Runs.seq_iff.mp rest
  obtain ⟨_,_,_,_,_,installed,rest⟩ := Runs.seq_iff.mp rest
  obtain ⟨_,_,_,_,_,decoded,rest⟩ := Runs.seq_iff.mp rest
  obtain ⟨_,_,_,_,_,minimum,_⟩ := Runs.seq_iff.mp rest
  have kept := (labelPrefix_preserved pub mac labelsFit (labels.seq intervals)).1
  have stop := room.stopFit
  have bounds := a.separated
  have base : readings m ((pub 0).val+48)=a.publicBase :=
    pins.arenaOperand a old fresh geometry.length gates outputs bitWidth off ell rfl (by omega)
  have before := header_le_publicBase a
  have middle := pins.below (room.primary.trans before) (extent.trans before)
    (fun addr inside => kept addr (base.symm ▸ inside))
  have fit := staticFits_of_arena a w (pub 0).val room.primary room.alphabet room.positive stop
  have bank : a.header.header+13+2*a.header.entries+a.header.a < 2^w := fit.bank
  have ⟨block,_⟩ := bootScalars_of_arena a w room.alphabet (Nat.pos_of_mul_pos_right room.payload) stop
  have len : geometry.length ≤ (raw).length := by simp only [TeamContraction.JointHeader.padded,TeamContraction.JointHeader.spelling,List.length_append,List.length_cons,List.length_replicate]; omega
  have power := (arenaExtents a).2.2
  obtain ⟨loaded,bc⟩ := resident_inputs pub m₂ (a.extension old) fresh geometry.length gates outputs bitWidth off ell
    a.header.d a.n a.header.blocks a.b a.h a.s middle.extension (shape ▸ fit) (by omega) block
  exact ofPublicBoot pub mac s₂ m₂ a f.dst geometry claims pad word (shape ▸ loaded) (congrArg Inputs.profile shape)
    bc (middle.arenaOperand a old fresh geometry.length gates outputs bitWidth off ell rfl (by omega))
    middle.saved middle.copy extent room ⟨⟨_,_,_⟩,(powers.seq (installed.seq decoded)).seq minimum⟩

end FiniteEvaluator.DeclarationReturn

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorPublishedWriterSources.lean
section

/-! # Signed scanner and declaration data on the actual published finite schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.GroupWeights Cube.LabelIndex Cube.Tally
open RoutingISA RoutingISA.LocalRow CubeHeaderInstall TeamContraction TeamContraction.JointHeader
open VPVNP.BurstRAM Evaluator Transmission FiniteEvaluator
open scoped Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
    (V : FieldRawLayout L S) (R header profile cells cables maxRows stride : ℕ)
    {dirLayout : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {pins : Pins.Layout}
    {pub : Arg → Word w} {slotted : Memory w} {base : ℕ}
    {I : Type*} [Fintype I] {cell : I → Fin cells} {id : I ↪ ℕ} {sizes : I → ℕ}

local_atom "ar" => planArena L R header profile cells cables maxRows stride
local_atom "rows" => Packing.Directory.Layout.directory dirLayout pp lp
local_atom "initialRAM" => Packing.Directory.ISA.publish slotted (Fin.val (pub 0)) base rows

variable (placement : SlottedWriter (planArena L R header profile cells cables maxRows stride) dirLayout pp lp pins pub slotted base cell id sizes)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (G : List Bool) (claims : List (List Bool)) (pad X : ℕ)
    (rawDecl : L.Declaration)
    (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
    (taskParams : SignedTaskArena.Parameters) (origin raw subtotal : ℕ)

local_atom "frame" => (pub 0).val
local_atom "index" => readCode (L.dimension+1) rawDecl.1
local_atom "axis" => Fin.ofNat (L.dimension+1) index
local_atom "decl" =>
  (Prod.mk axis (fun (p : Sym2 (Fin L.alphabet)) (j : Fin (L.dimension+1)) => readCode ((ar).header.cap+1) (rawDecl.2 p j)))
local_atom "group" => declaredTeam ar decl L.label V.recv V.dataWidth R
local_atom "sch" => scheduleGroups L.dimension (selectorWidth L.dimension L.alternatives L.copies)
local_atom "task" => signedPlanArena L R header profile cells cables maxRows stride table taskParams
local_atom "prev" => PackedHistoryCircuit.routingExtension
  ((signedPlanArena L R header profile cells cables maxRows stride table taskParams).extension raw f.team subtotal old)
  dirLayout origin cables cells

include placement

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The complete schedule on an arbitrary raw finite declaration recovers the
decoder and all operands of the field writer on its actual returned memory.
The owner function comes from the finite packet's real labels and receiving rows. -/
theorem published_writer_sources
    (room : SignedPrep.PinnedRawInput («ar» := planArena L R header profile cells cables maxRows stride)
      (D := dirLayout) (pp := pp) (lp := lp) (pub := pub) (slotted := slotted) (base := base)
      f (PackedHistoryCircuit.routingExtension
        ((signedPlanArena L R header profile cells cables maxRows stride table taskParams).extension raw f.team subtotal old)
        dirLayout origin cables cells) fresh gates outputs width off ell controls G claims pad rawDecl R X)
    (replay : (ar).ReplayRoom w (readings pub 0))
    (number : L.Cell ≃ Fin (LabelIndex.layout frame (readings initialRAM)).cells)
    (edgeOrd : N.CrossingEdge L.cell ↪ Fin (LabelIndex.layout frame (readings initialRAM)).cableCount)
    (dataOrd : V.Operand ↪ Fin (LabelIndex.layout frame (readings initialRAM)).deliveryCount)
    (traffic : RowPlacement (networkRows N L.cell V.recv V.dataWidth)
      (fromTables (LabelIndex.layout frame (readings initialRAM)) (readings initialRAM) room.labels.endpoints)
      number (edgeOrd.sumMap dataOrd))
    (labels : L.label=meanPackedLabel N L.cell V.recv V.dataWidth
      ((List.finRange (LabelIndex.layout frame (readings initialRAM)).cells).map number.symm)
      L.dimension L.alphabet (by have h := room.alphabet; change 2 ≤ L.alphabet at h; omega))
    (space : (task).after.packed ≤ 2^w) {es out after}
    (running : Runs pub mac sch reg initialRAM es out after) :
    ∃ selected : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg initialRAM,
      let input := powerHeaderImage ar f.dst (readings selected.val.2.2)
      let owner := (ar).receivingOwner frame axis R input
      Nonempty (DeclarationReturn decl pub mac) ∧
      ∃ H : WriterHistory L.dimension (selectorWidth L.dimension L.alternatives L.copies)
          pub mac reg initialRAM es out after,
        ReturnedWriters ar dirLayout pp lp owner decl group pins H ∧
        SharedCubeWords task decl group f.team (readings pub) (readings H.sharedInput) (rows).length := by
  obtain ⟨tr,next,selected,labelRun,_,_,source,full⟩ := V.field_schedule R header profile cells cables maxRows stride placement
    f prev fresh gates outputs width off ell controls mac reg G claims pad X rawDecl room.boot room.geometry
    room.frameSpace room.copied room.alphabet room.blocks room.bank room.arena room.labels room.cells room.teamCount
    room.budget room.million room.scaled room.controlLow room.pointers room.processors room.payload room.fields
    room.rawSpace room.records number edgeOrd dataOrd traffic labels
  obtain ⟨_,H,written⟩ := full.2 running
  obtain ⟨valid,parsed⟩ := DeclarationReturn.ofWriterHistory pub mac reg initialRAM ar G claims pad rawDecl f prev
    fresh gates outputs width off ell room.boot room.geometry room.copied replay room.labels H
  have same : axis = ⟨index,valid.1⟩ := Fin.ext (Nat.mod_eq_of_lt valid.1)
  refine ⟨⟨(tr,next,selected),labelRun⟩,?_⟩
  intro input owner
  refine ⟨by rw [same]; exact parsed,H,written,?_⟩
  exact H.shared_cube_words task old dirLayout origin cables cells raw f.team subtotal fresh G.length gates outputs width
    off ell decl group written room.boot space room.frameSpace replay.axes controls f.team input source

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedRetainedReportUse.lean
section

/-! # Physical use values in the chronological owned report ledger

Invert the real cell/bundle order, recover the selected original source and
copy, and read the corresponding power bit from the prewired witness.
The layout of every source bundle is the actual padded seed layout.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes BottomReports Cover TeamContraction GridPlacement
open Diagonal.CellEntries Diagonal.ExternalSew DiagonalTallyCellReports Inherited
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {N leaves : ℕ} (origin : Fin N ≃ Fin leaves × (Fin q → Deck (depth+2)))
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin s) (edges : (W.routedFine position).Edge ↪ Fin m)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa)
    {copies : ℕ} (slot base : Fin N → ℕ) (bank : Fin N → ℕ → Bool)

/-- Equality used by the original routed deck's incidence and hidden wire read. -/
noncomputable local instance reportDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _

local_atom "cap₀" => seedSiteCapacity n r q depth
local_atom "pack₀" => routedPacking position W.route (fun _ => le_rfl)

/-- The report source at its original bundle ordinal, with its true opaque
body, host base, multiplicity and selected fine assignment. -/
noncomputable abbrev retainedBundle (j : Fin N) : ReportBundle :=
  W.seedUseBundle position code sites edges ports channels groups (origin j).2 (slot j) (base j) copies (bank j)

/-- Relative report suffix at a named original bundle ordinal. -/
noncomputable abbrev retainedReportStart (j : Fin N) := 3*cap₀+incoming (W.seedGrouped position) (origin j).2

local_atom "bs₀" => W.retainedBundle (copies := copies) position origin code sites edges ports channels groups slot base bank
local_atom "start₀" => W.retainedReportStart position origin
local_atom "marks₀" => W.reportMark position origin code sites edges ports start₀ bs₀ (fun _ => rfl)
variable {Gadget : Type} (hidden : Fin leaves → Fin copies → W.Hidden position)
    (cables : Fin leaves → Fin copies → (W.seedGrid position).Assignment)
    (exterior : Fin leaves → Fin copies → Ports (fun _ : Fin r × Fin (publicWidth G) => 1))

/-- The exact formal power bit at the original site's own cell and copy,
on a complete hidden, cable and exterior assignment of that leaf. -/
noncomputable def retainedPower (i : Fin copies) (v : Fin leaves × WeightSites n g r d) : Bool :=
  let words := W.seedWords (Gadget := Gadget) position (hidden v.1 i)
  words.selected (words.site ((),v.2)) (fun e => cables v.1 i e.val) (fun p => exterior v.1 i p.val) ((),v.2)

local_atom "power₀" => W.retainedPower (Gadget := Gadget) position hidden cables exterior
variable (readFine : ∀ (j : Fin N) (i : Fin copies) k, bank j (base j+i.val*(W.seedUseHeader position (origin j).2 (slot j) (base j) copies).stride+k.val) =
    physicalBits (cell position W.route) position (hidden (origin j).1 i) (routedPacking position W.route (fun _ => le_rfl)) edges ports (origin j).2
      (fun e => cables (origin j).1 i e.val) (fun p => exterior (origin j).1 i p.val) k)
variable (alive : ∀ (j : Fin N) (i : Fin copies),W.seedTags (Gadget := Gadget) position (hidden (origin j).1 i)
    (origin j).2 (fun e => cables (origin j).1 i e.val) (fun p => exterior (origin j).1 i p.val) ≠ 0)
include readFine alive

set_option maxHeartbeats 1600000 in
/-- The actual retained site's bank bit equals the formal bit at the recovered
power slot, with the source's true physical owner and copy. -/
theorem retained_source_bit (j : Fin N) (k : Fin (bs₀ j).positions.length) (i : Fin copies) :
    (bs₀ j).uses (finProdFinEquiv (k,i)) = power₀ i (marks₀ j k).val := by
  let u := W.sidecarEquiv position code sites edges ports (origin j).2 (start₀ j) k
  let z := hidden (origin j).1 i
  let words := W.seedWords (Gadget := Gadget) position z
  let get (v : (W.seedGrid position).Site) := words.selected v (fun e => cables (origin j).1 i e.val)
    (fun p => exterior (origin j).1 i p.val) ((),u.val)
  have source := W.seedUseBundle_selected position code sites edges ports channels groups (origin j).2
    (slot j) (base j) copies z (fun e => cables (origin j).1 i e.val) (fun p => exterior (origin j).1 i p.val)
    (bank j) i k (readFine j i) (alive j i)
  apply source.trans
  exact congrArg get u.property.symm

variable {C : ℕ} (owner : Fin N → Fin C) (team : Fin C → ℕ) (current : ℕ)
    {l : ReportLayout} (cs : List (ReportCell l)) (cells : Fin cs.length ≃ {c : Fin C // team c = current})
    (grouped : ∀ i : Fin cs.length, cs[i].bundles = (BundleDirectory.sourceRows owner (cells i).val.val).map
      (W.retainedBundle (copies := copies) position origin code sites edges ports channels groups slot base bank))
local_atom "source₀" => W.reportUseEquiv position origin code sites edges ports start₀ bs₀ (fun _ => rfl)
  owner team current cs cells grouped (fun _ => rfl)

/-- The chronological native occurrence reads the exact selected formal
prewired power bit after recovering the true original leaf and copy. -/
theorem reportUse_selected (u : UseOccurrence cs) :
    let a := source₀ u
    cs[u.1].bundles[u.2.1].uses u.2.2 = power₀ a.1 a.2.val :=
  ownedUse_bit cs owner team current cells bs₀ grouped (W.weightRow position origin) (fun _ => rfl) marks₀
    power₀ (fun j k i => W.retained_source_bit position origin code sites edges ports channels groups slot base bank
      hidden cables exterior readFine alive j k i) u

/-- The actual chronological operand is ready for the native ledger's
permutation theorem: its coordinate and binary increment are both recovered
from the same retained source/copy and true prewired selected bit. -/
theorem reportUse_pair (u : UseOccurrence cs) :
    let a := source₀ u
    occurrencePair cs u = (code a.2.val.2.1,if power₀ a.1 a.2.val then 2^a.2.val.2.2.val else 0) := by
  intro a
  have fields := W.reportUse_fields position origin code sites edges ports start₀ bs₀ (fun _ => rfl)
    owner team current cs cells grouped (fun _ => rfl) u
  have selected := W.reportUse_selected position origin code sites edges ports channels groups slot base bank
    hidden cables exterior readFine alive owner team current cs cells grouped u
  unfold occurrencePair ReportBundle.usePair
  rw [fields.1,fields.2,selected]

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedPhysicalRoomReportRows.lean
section

/-! # Source rows and unary uses in the selected signed report allocation

Original bundle ordinals enumerate a leaf and a seed-grid tile. The one-copy
mark list is the sidecar read from that tile's true compact packet. Repeating
those marks for every genuine original copy counts exactly one occurrence for
each batch, grammar label and exponent place before filtering by final owner.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes BottomReports Cover TeamContraction GridPlacement
open Diagonal.CellEntries Diagonal.ExternalSew DiagonalTallyCellReports DiagonalTallyAllocation RoutingISA.SignedTaskArena
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical BigOperators

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    {N leaves copies : ℕ}
    (wits : Fin leaves → WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (origin : Fin N ≃ Fin leaves × (Fin q → Deck (depth+2)))
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (sites : ∀ i, ((wits i).routedFine position).Site ↪ Fin s)
    (edges : ∀ i, ((wits i).routedFine position).Edge ↪ Fin m)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa)
    (slot base : Fin N → ℕ) (bank : Fin N → ℕ → Bool)

local_atom "V" => (Fin q → Deck (depth+2))
local_atom "marked" => seedSiteCapacity n r q depth
local_atom "expBits" => Nat.clog 2 (r*(2*d.val+1)+1)
local_atom "Label" => GrammarLabel (Fin n × Bool) (Fin g) n

/-- Each actual source ordinal carries its original leaf's own routed seed
box, opaque factor body, sidecar, repetition and receiving-bank bits. -/
noncomputable abbrev physicalReportRow (j : Fin N) : ReportBundle :=
  let i := (origin j).1
  (wits i).seedUseBundle position code (sites i) (edges i) ports channels groups (origin j).2
    (slot j) (base j) copies (bank j)

local_atom "source" => physicalReportRow (copies:=copies) wits position origin code sites edges
  ports channels groups slot base bank

/-- The original bundle count, the one-copy mark bound, and the global
expanded use count hold for independent choices of every leaf witness. -/
theorem physicalReportInventory :
    N = leaves*GridHosts.tileCount q depth ∧ (∀ j, (source j).positions.length ≤ marked) ∧
    (∑ j, (source j).useCount) = leaves*Fintype.card Label*expBits*copies := by
  have count : N=leaves*GridHosts.tileCount q depth := by
    simpa only [Fintype.card_prod,Fintype.card_fin,GridHosts.tileCount] using Fintype.card_congr origin
  refine ⟨count,fun j => (wits (origin j).1).seedPositions_length position code (sites _) (edges _) ports _,?_⟩
  let next (i : Fin leaves) (v : V) := 3*marked + Inherited.incoming ((wits i).seedGrouped position) v
  let uses (z : Fin leaves × V) :=
    ((wits z.1).sidecarPositions position code (sites z.1) (edges z.1) ports z.2 (next z.1 z.2)).length*copies
  change (∑ j, uses (origin j)) = _
  rw [origin.sum_comp uses,Fintype.sum_prod_type]
  exact sidecar_total_witnesses position code ports leaves copies wits sites edges next

variable (arena : RoutingISA.CubeArena.Layout) {H : ℕ}
    (teamNumbers : Fin leaves × Fin copies ↪ Fin arena.teams) (params : GrammarLabel (Fin n × Bool) (Fin g) n ↪ Fin H)
    (gadgets word : ℕ)
local_atom "bound" => reportBounds arena (leaves*GridHosts.tileCount q depth) marked H expBits gadgets word

include teamNumbers params in
/-- All source-side premises of the native report allocator hold for the
actual seed rows and the selected physical reservation. In particular every
retained bundle contributes its six fixed supplemental words even if empty. -/
theorem physicalReportRows_room (owner : Fin N → Fin arena.cells) :
    N=(bound).bundles ∧ (∀ j, (source j).positions.length ≤ (bound).marked) ∧
    (∑ j, (source j).useCount) ≤ (bound).uses ∧
    ∀ cell : Fin arena.cells, supplementWords ((BundleDirectory.sourceRows owner cell.val).map source) ≤
      (bound).supplementStride := by
  obtain ⟨count,marks,total⟩ := physicalReportInventory (copies:=copies) wits position origin code sites
    edges ports channels groups slot base bank
  have teams : leaves*copies ≤ arena.teams := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_embedding teamNumbers
  have pars : Fintype.card Label ≤ H := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding params
  refine ⟨count,marks,?_,?_⟩
  · rw [total]
    calc
      leaves*Fintype.card Label*expBits*copies = (leaves*copies)*(Fintype.card Label*expBits) := by ring
      _ ≤ arena.teams*(H*expBits) := Nat.mul_le_mul teams (Nat.mul_le_mul_right _ pars)
  · intro cell
    have supp := report_supplement arena N marked H expBits gadgets word owner cell source marks
    change _ ≤ (leaves*GridHosts.tileCount q depth)*(9*marked+6)
    change _ ≤ N*(9*marked+6) at supp
    exact count ▸ supp

include teamNumbers params in
/-- The physical signed layout and retained original row directory supply the
report scanner's complete allocation certificate. The receiving hypothesis
is the actual bank width of each named local cell. -/
theorem physicalReportAllocation (task : Layout) (geometry : task.cube=arena)
    (chosen : task.p.report=bound) (banks : RoutingISA.CellBanks.Layout)
    (bankCells : banks.cells=arena.cells) (bankBase : banks.bankStart=arena.cellBank)
    (bankWidth : banks.stride=arena.cellStride) (frame control header body zeroAddr : ℕ)
    (lower : frame+96 ≤ arena.cellBank) (owner : Fin N → Fin arena.cells)
    (team : Fin arena.cells → ℕ) (current : ℕ)
    (cs : List (ReportCell (reportLayout task.before task.after frame control H header body zeroAddr)))
    (cells : Fin cs.length ≃ {v : Fin arena.cells // team v=current})
    (numbers : ∀ i, cs[i].number=(cells i).val.val)
    (grouped : ∀ i : Fin cs.length, cs[i].bundles=(BundleDirectory.sourceRows owner (cells i).val.val).map source)
    (receive : ∀ c∈cs, c.external=banks.bank c.number ∧ c.supplied+c.tailWidth ≤ banks.stride) :
    ReportAllocation task.before task.after banks (reportLayout task.before task.after frame control H header body zeroAddr)
      cs task.after.reportCursor := by
  obtain ⟨cnt,marks,uses,supp⟩ := physicalReportRows_room wits position origin code sites edges ports
    channels groups slot base bank arena teamNumbers params gadgets word owner
  have cellsEq : task.before.bound.cells=arena.cells := congrArg Bounds.cells chosen
  have before : banks.bankStart+banks.cells*banks.stride ≤ task.before.start := by
    rw [bankBase,bankCells,bankWidth]
    change arena.stop ≤ _
    rw [← geometry]
    apply LE.le.trans _ task.constants_le_before
    unfold RoutingISA.CubeConstants.arenaEnd RoutingISA.CubeConstants.idBase
    omega
  have after : task.before.limit ≤ task.after.start := by
    change _ ≤ task.before.limit+3*task.cube.cells+7*task.cube.cells+
      task.p.scratchStride*task.cube.cells+task.p.burstStride*task.cube.cells
    omega
  apply ReportAllocation.of_sourceRows task.before task.after banks frame control H header body zeroAddr cs
    cellsEq.ge owner team current cells source numbers grouped (bankCells.trans cellsEq.symm) rfl
    (bankBase.symm ▸ lower) before after receive
  · rw [show task.before.bound=bound from chosen]; exact supp
  · rw [show task.after.bound=bound from chosen]; exact cnt.le
  · rw [show task.after.bound=bound from chosen]; exact marks
  · rw [show task.after.bound=bound from chosen]; exact uses

/-- Instantiate the original power-slot injection for the canonical single
seed witness and the actual stable final-owner enumeration. No report bits
are spent a second time when several seeds end in the same final cell. -/
noncomputable def retainedOwnedPowerEmbedding
    (W : WiredWitness G d D q depth order state)
    (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (owner : Fin N → Fin arena.cells) (team : Fin arena.cells → ℕ) (current : ℕ)
    {l : ReportLayout} (cs : List (ReportCell l)) (cells : Fin cs.length ≃ {v : Fin arena.cells // team v=current})
    (ordered : ∀ i : Fin cs.length, cs[i].bundles = (BundleDirectory.sourceRows owner (cells i).val.val).map
      (W.retainedBundle (copies:=copies) position origin code siteID edgeID ports channels groups slot base bank)) :
    ((v : {v : Fin arena.cells // team v=current}) × UsePositions ((BundleDirectory.sourceRows owner v.val.val).map
      (W.retainedBundle (copies:=copies) position origin code siteID edgeID ports channels groups slot base bank))) ↪
      PowerSlot (Fin arena.teams) (Fin H) expBits :=
  W.ownedPowerEmbedding position origin code siteID edgeID ports (W.retainedReportStart position origin)
    (W.retainedBundle (copies:=copies) position origin code siteID edgeID ports channels groups slot base bank)
    (fun _ => rfl) owner team current cs cells ordered (fun _ => rfl) teamNumbers params
    (fun v => (BundleDirectory.sourceRows owner v.val).map
      (W.retainedBundle (copies:=copies) position origin code siteID edgeID ports channels groups slot base bank)) ordered

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedRetainedSiteReportUse.lean
section

/-! # Retained report uses with site-dependent assignments

Each original deck site can supply its own cable and exterior assignment for
each copy of a leaf. Decoding a retained occurrence recovers the site at which
to evaluate those assignments.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes BottomReports Cover TeamContraction GridPlacement
open Diagonal.CellEntries Diagonal.ExternalSew DiagonalTallyCellReports
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {N leaves : ℕ} (origin : Fin N ≃ Fin leaves × (Fin q → Deck (depth+2)))
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin s)
    (edges : (W.routedFine position).Edge ↪ Fin m)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin p)
    (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa)
    {copies : ℕ} (slot base : Fin N → ℕ) (bank : Fin N → ℕ → Bool)

attribute [local instance] reportDeckEq

local_atom "bs₀" => W.retainedBundle (copies := copies) position origin code sites edges ports channels groups slot base bank
local_atom "start₀" => W.retainedReportStart position origin
local_atom "marks₀" => W.reportMark position origin code sites edges ports start₀ bs₀ (fun _ => rfl)

variable {Gadget : Type} (hidden : Fin leaves → Fin copies → W.Hidden position)
    (cables : Fin leaves → (Fin q → Deck (depth+2)) → Fin copies → (W.seedGrid position).Assignment)
    (exterior : Fin leaves → (Fin q → Deck (depth+2)) → Fin copies → Ports (fun _ : Fin r × Fin (publicWidth G) => 1))

/-- Evaluate the power slot using the assignment at the slot's original site
and the recovered leaf and copy. -/
noncomputable def retainedPowerAt (i : Fin copies) (v : Fin leaves × WeightSites n g r d) : Bool :=
  let words := W.seedWords (Gadget := Gadget) position (hidden v.1 i)
  let c := words.site ((),v.2)
  words.selected c (fun e => cables v.1 c i e.val) (fun p => exterior v.1 c i p.val) ((),v.2)

local_atom "power₀" => W.retainedPowerAt (Gadget := Gadget) position hidden cables exterior

variable (readFine : ∀ (j : Fin N) (i : Fin copies) k,
    bank j (base j+i.val*(W.seedUseHeader position (origin j).2 (slot j) (base j) copies).stride+k.val) =
      physicalBits (cell position W.route) position (hidden (origin j).1 i)
        (routedPacking position W.route (fun _ => le_rfl)) edges ports (origin j).2
        (fun e => cables (origin j).1 (origin j).2 i e.val) (fun p => exterior (origin j).1 (origin j).2 i p.val) k)
    (alive : ∀ (j : Fin N) (i : Fin copies),
      W.seedTags (Gadget := Gadget) position (hidden (origin j).1 i) (origin j).2
        (fun e => cables (origin j).1 (origin j).2 i e.val) (fun p => exterior (origin j).1 (origin j).2 i p.val) ≠ 0)
include readFine alive

set_option maxHeartbeats 1600000 in
/-- Each source bundle reads the power bit using the assignment at the site
identified by its sidecar. -/
theorem retained_source_bit_at (j : Fin N) (k : Fin (bs₀ j).positions.length) (i : Fin copies) :
    (bs₀ j).uses (finProdFinEquiv (k,i)) = power₀ i (marks₀ j k).val := by
  let u := W.sidecarEquiv position code sites edges ports (origin j).2 (start₀ j) k
  let z := hidden (origin j).1 i
  let words := W.seedWords (Gadget := Gadget) position z
  let get (v : (W.seedGrid position).Site) := words.selected v
    (fun e => cables (origin j).1 v i e.val) (fun p => exterior (origin j).1 v i p.val) ((),u.val)
  have source := W.seedUseBundle_selected position code sites edges ports channels groups (origin j).2
    (slot j) (base j) copies z (fun e => cables (origin j).1 (origin j).2 i e.val)
    (fun p => exterior (origin j).1 (origin j).2 i p.val) (bank j) i k (readFine j i) (alive j i)
  exact source.trans (congrArg get u.property.symm)

variable {C : ℕ} (owner : Fin N → Fin C) (team : Fin C → ℕ) (current : ℕ)
    {l : ReportLayout} (cs : List (ReportCell l)) (cells : Fin cs.length ≃ {c : Fin C // team c = current})
    (grouped : ∀ i : Fin cs.length, cs[i].bundles = (BundleDirectory.sourceRows owner (cells i).val.val).map
      (W.retainedBundle (copies := copies) position origin code sites edges ports channels groups slot base bank))

local_atom "source₀" => W.reportUseEquiv position origin code sites edges ports start₀ bs₀ (fun _ => rfl)
  owner team current cs cells grouped (fun _ => rfl)

/-- The chronological use reads the power bit at its recovered original site. -/
theorem reportUse_selected_at (u : UseOccurrence cs) :
    let a := source₀ u
    cs[u.1].bundles[u.2.1].uses u.2.2 = power₀ a.1 a.2.val :=
  ownedUse_bit cs owner team current cells bs₀ grouped (W.weightRow position origin) (fun _ => rfl) marks₀
    power₀ (fun j k i => W.retained_source_bit_at position origin code sites edges ports channels groups slot base bank
      hidden cables exterior readFine alive j k i) u

/-- The chronological ledger operand uses the recovered parameter, bit place
and assignment at the original source site. -/
theorem reportUse_pair_at (u : UseOccurrence cs) :
    let a := source₀ u
    occurrencePair cs u = (code a.2.val.2.1,if power₀ a.1 a.2.val then 2^a.2.val.2.2.val else 0) := by
  intro a
  have fields := W.reportUse_fields position origin code sites edges ports start₀ bs₀ (fun _ => rfl)
    owner team current cs cells grouped (fun _ => rfl) u
  have selected := W.reportUse_selected_at position origin code sites edges ports channels groups slot base bank
    hidden cables exterior readFine alive owner team current cs cells grouped u
  unfold occurrencePair ReportBundle.usePair
  rw [fields.1,fields.2,selected]

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end
