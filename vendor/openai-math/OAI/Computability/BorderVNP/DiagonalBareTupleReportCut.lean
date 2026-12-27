-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.CubeRouteCompletedPreparation
import OAI.Computability.BorderVNP.DiagonalLocalPacketFinish
import OAI.Computability.BorderVNP.FiniteEvaluatorPublicFiber
import OAI.Computability.BorderVNP.DiagonalIssuedProfileHeader
import OAI.Computability.BorderVNP.FiniteEvaluatorTaskReadback
import OAI.Computability.BorderVNP.DiagonalAdmittedSourceCuts
import OAI.Computability.BorderVNP.DiagonalReturnedClaimClock
import OAI.Computability.BorderVNP.DiagonalRecoveredBootVisitCharges
import OAI.Computability.BorderVNP.PackedRetainedSiteReportUse
import OAI.Computability.BorderVNP.DiagonalSignedReceivedSupplyRoom
import OAI.Computability.BorderVNP.DiagonalCalendarArgumentScalars
import OAI.Computability.BorderVNP.FragmentTaskDirectoryFields
import OAI.Computability.BorderVNP.DiagonalPinnedOwnerReceipt
import OAI.Computability.BorderVNP.DiagonalOriginalOwnedLow
import OAI.Computability.BorderVNP.DiagonalCalendarPlannerTask
import OAI.Computability.BorderVNP.DiagonalAdmittedOriginalRegistrations

set_option Elab.async true

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalSourceOwnedLookup.lean
section

/-! # Reading the selected gadget deck at the actual source-owned return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.Inherited Packing.Inherited.Placement
open Scatter.Assignment Diagonal.CellEntries
open scoped Classical

variable {D ne n d blocks b h K s : ℕ} {P Cell Team : Type} [Fintype P] [DecidableEq Cell]
  {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Cell) (edge : N.Edge ↪ Fin ne)
  (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
  (q : Routed (b:=b) (s:=s) owners)

omit [DecidableEq Cell] in
/-- The three physical payload arrays of the recovered path are exactly the
ones installed by the routed tape, at both native base addresses. -/
theorem rawPath_banks (bank : (c : Cell) → Fin (externalBase N cell c (placedSize N state)) → Bool)
    (packet single : ℕ) :
    NativeLedger.pathBanks (rawPath N cell edge state owners q bank) packet single =
      bankData q.2 packet single := rfl

end Cube.Physical.NativeAssignments

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Scatter Scatter.Assignment SignedPrep TeamRows Tally
open DiagonalTallyPacketEmit CellMacro.Generator JointHeader ProcessorSlots SignedTaskArena FiniteEvaluator
open private recover_decoded from OAI.Computability.BorderVNP.CubeRouteCompletedPreparation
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

local_atom "data" => bankData q.val.val.2 sa.cube.header.packetBase sa.cube.singleBank
local_atom "numbering" => Fin.valEmbedding ∘ owners q.val.val.1

private theorem declared_shared_image
    (v : NativeAssignments.Routed (b:=sa.cube.b) (s:=sa.cube.s) owners)
    (D : LengthDeclaration sa.cube.n sa.cube.header.d)
    (h : Routed.trueDeclaration sa.cube.b sa.cube.s v.1 = D) :
    let a : DeclaredShared sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.K sa.cube.s D :=
      h ▸ Routed.physicalShared owners v
    sharedWords D a=(Routed.encode owners v).shared ∧ a.1.val=v.1 := by
  subst D
  exact ⟨(Routed.encode_shared owners v).symm,rfl⟩

/-- Decode the public selector once and recover this very original assignment
from the replayed writer and its installed ownership scan. -/
theorem PreparationFrame.replay_observed_owned
    (template : Frame) (slots : ℕ) {teams : Fin (R+1) → TeamHistory w}
    (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner F.origin F.stride
      teams (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u)))
    (writer : SharedWriters f F.rows (F.source z.1)) (rows : f.receivedRows F.rows F.group=(raw).val)
    (handoff : OwnedHandoff f F.rows (F.source z.1) sa.cube decl F.group template sa.id slots family)
    (groupMap : F.group = owners q.val.val.1)
    : ObservedOwned sa.cube decl F.group family owners (f.receivedRows F.rows F.group) q.val.val := by
  have observed : ∃ path, ObservedOwned sa.cube decl F.group family owners (f.receivedRows F.rows F.group) path := by
    let q₀ := q.val.val
    have declEq : Routed.trueDeclaration sa.cube.b sa.cube.s q₀.1 = decl := q.val.property
    let transported : DeclaredShared sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.K sa.cube.s decl :=
      declEq ▸ Routed.physicalShared owners q₀
    have restored := declared_shared_image sa q₀ decl declEq
    exact (recover_decoded sa.cube decl F.group family owners writer (F.frame z.1) handoff transported
      (restored.1.trans rows.symm) (groupMap.trans (congrArg owners restored.2.symm))).exists
  let seen (v : Symbols sa.cube.header.d → List Bool) := ∃ a, ObservedOwned sa.cube decl F.group family owners v a
  have exactReceipt := (B raw).observedReceipt physical ((congrArg seen rows).mp observed)
  simp only [Equiv.apply_symm_apply] at exactReceipt
  have actual : ObservedOwned sa.cube decl F.group family owners (f.receivedRows F.rows F.group) q.val.val :=
    (congrArg (fun v => ObservedOwned sa.cube decl F.group family owners v q.val.val) rows).mpr exactReceipt
  exact actual

/-- The live register bank and memory in the reconstructed ownership segment
carry the gadget IDs of the declared route, for arbitrary original report
guesses. The owner and packet lookups use the same routing witness. -/
theorem PreparationFrame.sourceEquiv_owned_lookup
    (template : Frame) (slots : ℕ) {teams : Fin (R+1) → TeamHistory w}
    (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner F.origin F.stride
      teams (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u)))
    (writer : SharedWriters f F.rows (F.source z.1)) (rows : f.receivedRows F.rows F.group=(raw).val)
    (handoff : OwnedHandoff f F.rows (F.source z.1) sa.cube decl F.group template sa.id slots family)
    (groupMap : F.group = owners q.val.val.1)
    (u : Fin (R+1)) (demand : ℕ)
    (ptr : LookupPointers
      (sa.lookupFrame (CubeVisits.teamList (data).axis sa.cube.header.blocks numbering u.val).length)
      sa.after.ids (readings (pub z.1 u) 0) (F.source z.1 u))
    (room : sa.after.packed ≤ 2^w)
    (capacity : (CubeVisits.teamList (data).axis sa.cube.header.blocks numbering u.val).length ≤
      sa.p.report.vertices)
    (width : argumentWidth sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s ≤ sa.p.report.cubeWidth) :
    CubePacket.WordPrepared (gadgetLookup sa (pub full.1 u) numbering u.val demand data)
      sa.id (pub full.1 u) (visited u).owned.val.2.2 := by
  have actual := F.replay_observed_owned sa fixed S B q template slots f writer rows handoff groupMap
  have deck := writer.returned_gadget_lookup sa (F.frame z.1) handoff actual u demand ptr room capacity width
  have same := F.sourceEquiv_owned_history fixed S B agree q reports
  let good (a : TeamRows.Returns (Fin (R+1)) sa.cube w) :=
    CubePacket.WordPrepared (gadgetLookup sa (a.pub u) numbering u.val demand data) sa.id (a.pub u) (a.output u)
  exact Eq.mpr (congrArg good same) deck

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSourceBootLookup.lean
section

/-! # Lookup of the signed packet at the ownership return of the reconstructed source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open PackedHistoryCircuit
open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Scatter Scatter.Assignment SignedPrep TeamRows Tally
open DiagonalTallyPacketEmit CellMacro.Generator JointHeader ProcessorSlots SignedTaskArena FiniteEvaluator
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

local_atom "data" => bankData q.val.val.2 sa.cube.header.packetBase sa.cube.singleBank
local_atom "numbering" => Fin.valEmbedding ∘ owners q.val.val.1

variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)}
    {group : Fin sa.cube.header.d → Fin (R+1)} {frame : ℕ} {guess : Fin (R+1) → ℕ → Bool}
    {dst ib hb sb : Fin (R+1) → ℕ}
    {epoch : ∀ x u, Returns epochPlacement (pub x u) (mac x u) (reg x u) (mem x u)}
    {published : ∀ x u, Returns Packing.Directory.ISA.program (pub x u) (mac x u)
      (epoch x u).val.2.1 (epoch x u).val.2.2}
    {endReg : HeaderExterior L header → Fin (R+1) → Bank w} {out : HeaderExterior L header → Fin (R+1) → Memory w}
    {events : HeaderExterior L header → Fin (R+1) → List (TeamRAM.Event w)}
    {W : ∀ x u, WriterHistory sa.cube.n (selectorWidth sa.cube.n sa.cube.K sa.cube.h) (pub x u) (mac x u)
      (published x u).val.2.1 (published x u).val.2.2 (events x u) (endReg x u) (out x u)}
    (reference : PreparationFrame.WriterProjection G L sa.cube D pp lp owner decl group frame header pin guess dst ib hb sb
      pub mac reg mem epoch published endReg out events W F)

include reference in
/-- At the route returned by the joint inverse, the genuine frozen boot of
this team supplies the descriptor and ID pointers for the owned deck. Its
branch and low memory are the ones used by the actual reference writer. -/
theorem PreparationFrame.sourceEquiv_boot_lookup
    (template : Frame) (slots : ℕ) {teams : Fin (R+1) → TeamHistory w}
    (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner F.origin F.stride
      teams (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u)))
    (writer : SharedWriters f F.rows (F.source z.1)) (rows : f.receivedRows F.rows F.group=(raw).val)
    (handoff : OwnedHandoff f F.rows (F.source z.1) sa.cube decl F.group template sa.id slots family)
    (groupMap : F.group = owners q.val.val.1)
    (u : Fin (R+1)) (demand : ℕ)
    (A : StartupArena)
    (emitted : ReturnedWriters sa.cube D pp lp owner decl group (G.pinLayout u (ib u) (hb u) (sb u)) (W z.1 u))
    {gen : Fragment IO} (hardware : Fin (R+1) → Bank w) (args : Fin (R+1) → UnitAddresses)
    (boot : BootedPinStart gen G (pub z.1) hardware args pin z.1.val u)
    (sub : Fin (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase).guessWidth → Bool)
    (memAt : mem z.1 u=(boot.pins sub).val.2.2)
    (head : (pub z.1 u 0).val=A.frame) (row : (args u).ibase=A.ibase) (col : (args u).hbase=A.hbase)
    (old : Fin 81 → Word w) (claimBase who subtotal : ℕ)
    (stored : ∀ j : Fin 81, j.val ∈ [14,40,49,52,53,16,48,50,51] →
      boot.memory ((pub z.1 u 0).val+31+j.val)=sa.extension claimBase who subtotal old j)
    {o clock fresh dest : ℕ} {output : Fin o → ℕ} {trace : List (TeamRAM.Event w)} {after : Bank w} {geo : Memory w}
    (geometry : GeometryReturn (pub z.1 u) (mac z.1 u) (reg z.1 u) (mem z.1 u) fresh dest clock output trace after geo)
    (sourceRoom : A.next ≤ fresh) (outputRoom : A.next ≤ dest)
    {edgeCap cellCap gap : ℕ}
    (placement : (Packing.RoutingOutputs.privateLayout A.frame dest edgeCap cellCap D.entries D.description gap).Image
      (readings geo) D.entries (readings (epoch z.1 u).val.2.2))
    (publishedAt : (published z.1 u).val.2.2=Packing.Directory.ISA.publish (epoch z.1 u).val.2.2 A.frame A.next
      (D.directory pp lp))
    (room : sa.after.packed ≤ 2^w)
    (secondary : A.next ≤ sa.cube.header.header)
    (capacity : (CubeVisits.teamList (data).axis sa.cube.header.blocks numbering u.val).length ≤
      sa.p.report.vertices)
    (width : argumentWidth sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s ≤ sa.p.report.cubeWidth) :
    CubePacket.WordPrepared (gadgetLookup sa (pub full.1 u) numbering u.val demand data)
      sa.id (pub full.1 u) (visited u).owned.val.2.2 := by
  have ptr := reference.sourceBootLookup sa z.1 u A emitted hardware args boot sub memAt head row col old
    claimBase who subtotal (CubeVisits.teamList (data).axis sa.cube.header.blocks numbering u.val).length stored
    geometry sourceRoom outputRoom placement publishedAt room secondary
  exact F.sourceEquiv_owned_lookup sa fixed S B agree q reports template slots f writer rows handoff groupMap u
    demand ptr room capacity width

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalBootLookupInputs.lean
section

/-! # The writer and boot evidence for a recovered ownership lookup -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace TeamContraction

open PackedHistoryCircuit
open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Scatter Scatter.Assignment SignedPrep TeamRows Tally
open DiagonalTallyPacketEmit CellMacro.Generator JointHeader ProcessorSlots SignedTaskArena FiniteEvaluator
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

local_atom "data" => bankData q.val.val.2 sa.cube.header.packetBase sa.cube.singleBank
local_atom "numbering" => Fin.valEmbedding ∘ owners q.val.val.1

/-- The global directory and the chronological epoch, publication and writer
histories whose source projection is used by this preparation frame. -/
structure PreparationFrame.LookupPublication where
  /-- Layout of the published demand directory. -/
  directory : Packing.Directory.Layout
  /-- Placement of private entrants in the directory. -/
  privatePlacement : ℕ → ℕ × ℕ
  /-- Placement of live entrants in the directory. -/
  livePlacement : ℕ → ℕ × ℕ
  /-- Processor receiving each directory entry. -/
  owner : ℕ → Fin (R+1)
  /-- Processor assigned to each shared symbol group. -/
  group : Fin sa.cube.header.d → Fin (R+1)
  /-- Base address of the reference frame. -/
  frame : ℕ
  /-- Proposed pin bits at each team. -/
  guess : Fin (R+1) → ℕ → Bool
  /-- Broadcast destination of each team. -/
  dst : Fin (R+1) → ℕ
  /-- Input-bank base of each team. -/
  ib : Fin (R+1) → ℕ
  /-- Saved-column base of each team. -/
  hb : Fin (R+1) → ℕ
  /-- Reference-bank base of each team. -/
  sb : Fin (R+1) → ℕ
  /-- Actual epoch-placement return for each exterior and team. -/
  epoch : ∀ x u, Returns epochPlacement (pub x u) (mac x u) (reg x u) (mem x u)
  /-- Directory publication starting from the corresponding epoch return. -/
  published : ∀ x u, Returns Packing.Directory.ISA.program (pub x u) (mac x u)
    (epoch x u).val.2.1 (epoch x u).val.2.2
  /-- Registers at the writer's return. -/
  endReg : HeaderExterior L header → Fin (R+1) → Bank w
  /-- RAM at the writer's return. -/
  out : HeaderExterior L header → Fin (R+1) → Memory w
  /-- Chronological trace of the writers. -/
  events : HeaderExterior L header → Fin (R+1) → List (TeamRAM.Event w)
  /-- Writer histories starting from the published directories. -/
  history : ∀ x u, WriterHistory sa.cube.n (selectorWidth sa.cube.n sa.cube.K sa.cube.h) (pub x u) (mac x u)
    (published x u).val.2.1 (published x u).val.2.2 (events x u) (endReg x u) (out x u)
  projection : PreparationFrame.WriterProjection G L sa.cube directory privatePlacement livePlacement owner decl
    group frame header pin guess dst ib hb sb pub mac reg mem epoch published endReg out events history F

/-- An actual startup and published directory on the chosen pin, including the
original signed packet and the geometry writer's return. -/
structure PreparationFrame.LookupStartup (u : Fin (R+1)) where
  /-- Returned reference writer whose input carries the lookup fields. -/
  publication : F.LookupPublication sa
  /-- Allocation of the startup banks. -/
  arena : StartupArena
  emitted : ReturnedWriters sa.cube publication.directory publication.privatePlacement publication.livePlacement
    publication.owner decl publication.group (G.pinLayout u (publication.ib u) (publication.hb u) (publication.sb u))
    (publication.history z.1 u)
  /-- Generator of the started machine's native library. -/
  generator : Fragment IO
  /-- Initial hardware registers of each team. -/
  hardware : Fin (R+1) → Bank w
  /-- Argument-bank addresses of each team. -/
  args : Fin (R+1) → UnitAddresses
  /-- Actual positive startup of the recovered team and exterior. -/
  boot : BootedPinStart generator G (pub z.1) hardware args pin z.1.val u
  /-- Pin choice that realizes the chosen start memory. -/
  sub : Fin (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase).guessWidth → Bool
  memAt : mem z.1 u=(boot.pins sub).val.2.2
  head : (pub z.1 u 0).val=arena.frame
  row : (args u).ibase=arena.ibase
  col : (args u).hbase=arena.hbase
  /-- Reference packet loaded by the original startup. -/
  packet : ReferencePacket w d
  loaded : BootHeaderState (G.processorFields u pin z.1.val (args u).ibase (args u).hbase (args u).starbase)
    (G.transferFrame u (args u).header (args u).dst) (args u).advice packet (pub z.1 u) (observed L z.1.val fixed)
    boot.out boot.memory
  /-- Literal words before installing the signed profile extension. -/
  old : Fin 81 → Word w
  /-- Number of geometry outputs. -/
  outputs : ℕ
  /-- Bound used in the geometry return. -/
  clock : ℕ
  /-- Beginning of the geometry's temporary allocation. -/
  fresh : ℕ
  /-- Base address at which the geometry outputs are written. -/
  dest : ℕ
  /-- Number of reserved profile bits. -/
  reserve : ℕ
  /-- Gate count of the installed geometry program. -/
  gates : ℕ
  /-- Word width of its output fields. -/
  fieldWidth : ℕ
  /-- Starting offset of the emitted geometry stripe. -/
  offset : ℕ
  /-- Width of the emitted geometry stripe. -/
  stride : ℕ
  literal : packet.extension=signedProfileExtension sa old publication.directory dest sa.cube.cables sa.cube.cells
    (rawAddress arena sa.cube.header.profile sa.cube.n sa.cube.header.d sa.cube.header.cap) u.val w
    fresh reserve gates outputs fieldWidth offset stride
  /-- Integer values emitted by the geometry run. -/
  output : Fin outputs → ℕ
  /-- Event trace of that geometry run. -/
  trace : List (TeamRAM.Event w)
  /-- Registers returned by the geometry run. -/
  after : Bank w
  /-- Memory returned by the geometry run. -/
  geo : Memory w
  geometry : GeometryReturn (pub z.1 u) (mac z.1 u) (reg z.1 u) (mem z.1 u) fresh dest clock output trace after geo
  sourceRoom : arena.next ≤ fresh
  outputRoom : arena.next ≤ dest
  /-- Reserved cable capacity of the private layout. -/
  edgeCap : ℕ
  /-- Reserved cell capacity of the private layout. -/
  cellCap : ℕ
  /-- Padding of the private layout. -/
  gap : ℕ
  placement : (Packing.RoutingOutputs.privateLayout arena.frame dest edgeCap cellCap publication.directory.entries
    publication.directory.description gap).Image (readings geo) publication.directory.entries
    (readings (publication.epoch z.1 u).val.2.2)
  publishedAt : (publication.published z.1 u).val.2.2=Packing.Directory.ISA.publish (publication.epoch z.1 u).val.2.2
    arena.frame arena.next (publication.directory.directory publication.privatePlacement publication.livePlacement)
  room : sa.after.packed ≤ 2^w
  secondary : arena.next ≤ sa.cube.header.header
  capacity : (CubeVisits.teamList (data).axis sa.cube.header.blocks numbering u.val).length ≤ sa.p.report.vertices
  cubeWidth : argumentWidth sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s ≤ sa.p.report.cubeWidth

/-- At one routed team, the startup snapshot and the genuine ownership
return. Both refer to the replay of the same declared shared words. -/
structure PreparationFrame.BootLookupAt (u : Fin (R+1)) extends F.LookupStartup sa fixed S q u where
  /-- Physical layout of the initial constant table. -/
  template : Frame
  /-- Number of rows in the indexed route table. -/
  slots : ℕ
  /-- Transmitting histories on the replayed exterior. -/
  teams : Fin (R+1) → TeamHistory w
  /-- Returned delivery on precisely those histories. -/
  delivery : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner F.origin F.stride
    teams (fun v => G.pinLayout v (F.inputBase v) (F.columnBase v) (F.referenceBase v))
  writer : SharedWriters delivery F.rows (F.source z.1)
  rows : delivery.receivedRows F.rows F.group=(raw).val
  handoff : OwnedHandoff delivery F.rows (F.source z.1) sa.cube decl F.group template sa.id slots family
  groupMap : F.group=owners q.val.val.1

/-- Replay this particular boot and publication for any report guess and
demand; all lookup inputs come from the attained native ownership state. -/
theorem PreparationFrame.BootLookupAt.prepared {u : Fin (R+1)}
    (physicalInputs : F.BootLookupAt sa fixed S B q u) (demand : ℕ) :
    CubePacket.WordPrepared (gadgetLookup sa (pub full.1 u) numbering u.val demand data)
      sa.id (pub full.1 u) (visited u).owned.val.2.2 := by
  let h := physicalInputs
  let ctl := rawAddress h.arena sa.cube.header.profile sa.cube.n sa.cube.header.d sa.cube.header.cap
  have fields := h.loaded.lookupFields sa h.old h.publication.directory h.dest sa.cube.cables sa.cube.cells ctl
    u.val w h.fresh h.reserve h.gates h.outputs h.fieldWidth h.offset h.stride h.literal
  exact F.sourceEquiv_boot_lookup sa fixed S B agree q reports h.publication.projection h.template h.slots h.delivery
    h.writer h.rows h.handoff h.groupMap u demand h.arena h.emitted h.hardware h.args h.boot h.sub h.memAt
    h.head h.row h.col h.old ctl u.val w fields h.geometry h.sourceRoom h.outputRoom h.placement h.publishedAt
    h.room h.secondary h.capacity h.cubeWidth

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalBootLookupOwnedHeader.lean
section

/-! # The real copied subtotal at the recovered table lookup's own source -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace TeamContraction

open PackedHistoryCircuit
open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Scatter Scatter.Assignment SignedPrep TeamRows Tally
open DiagonalTallyPacketEmit CellMacro.Generator JointHeader ProcessorSlots SignedTaskArena FiniteEvaluator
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

local_atom "data" => bankData q.val.val.2 sa.cube.header.packetBase sa.cube.singleBank
local_atom "numbering" => Fin.valEmbedding ∘ owners q.val.val.1

open PackedHistoryCircuit SignedTaskArena

/-- The header seed and reader words belong to the same restored native
visit as the gadget deck. Its single lookup witness supplies the original
boot, the public publisher, the source writer and the ownership scanner. -/
theorem PreparationFrame.BootLookupAt.ownedReadback {u : Fin (R+1)}
    (h : F.BootLookupAt sa fixed S B q u)
    (p : PositiveFields sa.cube.header.profile sa.cube.n sa.cube.header.d sa.cube.header.cap sa.cube.teams sa.dim w)
    (observedHeader : p.bits=observed L z.1.val fixed)
    (broadcast : (h.args u).dst=h.arena.broadcastBase)
    (size : h.arena.header=PositiveFields.width sa.cube.header.profile sa.cube.n sa.cube.header.d sa.cube.header.cap
      sa.cube.teams sa.dim w)
    (teams : sa.cube.teams=R+1) (teamFit : R+1<2^w) (hw : 0<w)
    {queries guesses gates : ℕ} (endFit : sa.endAddress w queries guesses gates<2^w)
    {entries indices : ℕ} (copies : entries*w≤h.arena.copied) (index : indices≤h.arena.count) :
    ReaderKept h.arena entries indices h.boot.memory (h.boot.pins h.sub).val.2.2 (visited u).owned.val.2.2 ∧
      HeaderSeed sa p (pub full.1 u)
        (rawAddress h.arena sa.cube.header.profile sa.cube.n sa.cube.header.d sa.cube.header.cap)
        u.val (visited u).owned.val.2.2 := by
  let P := h.publication
  have seed := h.boot.taskHeader sa h.arena p h.packet h.old P.directory h.dest sa.cube.cables sa.cube.cells
    h.fresh h.reserve h.gates h.outputs h.fieldWidth h.offset h.stride h.literal
    (by simpa only [observedHeader] using h.loaded) broadcast size teams h.secondary endFit teamFit le_rfl hw
  have source := P.projection.sourceBanks G L sa.cube P.directory P.privatePlacement P.livePlacement P.owner decl
    P.group P.frame header pin P.guess P.dst P.ib P.hb P.sb pub mac reg mem P.epoch P.published P.endReg P.out
    P.events P.history F z.1 u h.arena sa rfl p h.hardware h.args h.boot h.sub h.memAt copies index h.row h.col
    h.head size seed h.geometry h.sourceRoom h.outputRoom h.placement h.publishedAt h.emitted h.secondary
  have observed := F.replay_observed_owned sa fixed S B q h.template h.slots h.delivery h.writer h.rows h.handoff h.groupMap
  exact F.sourceEquiv_owned_banks sa fixed S B agree q reports h.template h.slots h.delivery h.writer h.rows
    h.handoff ⟨_,observed⟩ h.arena p u _ _ _ source.1 source.2.1 source.2.2 h.head h.secondary copies index size

/-- The subtotal header for a semantic finish needs no capacity premise on
the independent reader destination. -/
theorem PreparationFrame.BootLookupAt.ownedHeader {u : Fin (R+1)}
    (h : F.BootLookupAt sa fixed S B q u)
    (p : PositiveFields sa.cube.header.profile sa.cube.n sa.cube.header.d sa.cube.header.cap sa.cube.teams sa.dim w)
    (observedHeader : p.bits=observed L z.1.val fixed)
    (broadcast : (h.args u).dst=h.arena.broadcastBase)
    (size : h.arena.header=PositiveFields.width sa.cube.header.profile sa.cube.n sa.cube.header.d sa.cube.header.cap
      sa.cube.teams sa.dim w)
    (teams : sa.cube.teams=R+1) (teamFit : R+1<2^w) (hw : 0<w)
    {queries guesses gates : ℕ} (endFit : sa.endAddress w queries guesses gates<2^w) :
    HeaderSeed sa p (pub full.1 u) (rawAddress h.arena sa.cube.header.profile sa.cube.n sa.cube.header.d sa.cube.header.cap)
      u.val (visited u).owned.val.2.2 :=
  (h.ownedReadback sa fixed S F B agree q reports p observedHeader broadcast size teams teamFit hw endFit
    (entries:=0) (indices:=0) (by simp) (Nat.zero_le _)).2

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalBootLookupOwnership.lean
section

/-! # The canonical delivery and ownership handoff at a replayed lookup -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace TeamContraction

open private runAt from OAI.Computability.BorderVNP.DiagonalSignedReceivedSupplyRoom
open PackedHistoryCircuit
open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Scatter Scatter.Assignment SignedPrep TeamRows Tally
open DiagonalTallyPacketEmit CellMacro.Generator JointHeader ProcessorSlots SignedTaskArena FiniteEvaluator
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

local_atom "data" => bankData q.val.val.2 sa.cube.header.packetBase sa.cube.singleBank
local_atom "numbering" => Fin.valEmbedding ∘ owners q.val.val.1

variable (publication : F.LookupPublication sa) (template : Frame)
local_atom "entries" =>
  (publication.directory.directory publication.privatePlacement publication.livePlacement).length
local_atom "slots" => entries+sa.cube.header.d.choose 2
local_atom "pack" =>
  CubeConstants.inArena template sa.cube.stop sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s
local_atom "ids" =>
  CubeConstants.idBase sa.cube.stop sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s

/-- The route inverse determines the actual transmitting array, its final
shared data and the installed dictionary at this owned scan. The native
installer in the returned builder proves the handoff on its exact register
and memory states. -/
theorem PreparationFrame.LookupPublication.replayedOwnershipFull
    (common : ∀ u, readings (pub z.1 u) 0=publication.frame)
    (space : sa.after.packed ≤ 2^w) (values : CubeConstants.valueBound sa.id<2^w)
    (room : sa.cube.ReplayRoom w publication.frame)
    (scanner : ∀ u : Fin (R+1), sa.cube.ScannerWords (readings (pub z.1 u) 0) u.val decl.1.val
      (fun j => (F.group j).val) (readings (pub z.1 u)) (F.source z.1 u) decl.2)
    (fields : ∀ u, CubeConstants.Fields pack (readings (pub z.1 u) 0) ids (F.source z.1 u)) :
    ∃ (H : Fin (R+1) → TeamHistory w)
      (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner F.origin F.stride
        H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
      f.table=F.tab ∧ f.row=F.row ∧ SharedWriters f F.rows (F.source z.1) ∧
      (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) ∧
      (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
        (F.guess u) (H u).initial) ∧ f.receivedRows F.rows F.group=(raw).val ∧
      OwnedHandoff f F.rows (F.source z.1) sa.cube decl F.group template sa.id slots family := by
  obtain ⟨H,f,tab,row,writer,actual,pins,rows⟩ := F.replayDelivery fixed raw
  refine ⟨H,f,tab,row,writer,actual,pins,rows,?_⟩
  have commonAt (u : Fin (R+1)) : readings (H u).pub 0=publication.frame := by
    rw [(actual u).1,common u]
  have tableAt (u : Fin (R+1)) : f.table=sa.cube.table (readings (H u).pub 0) slots := by
    rw [commonAt]
    exact tab.trans publication.projection.table
  have roomAt (u : Fin (R+1)) : sa.cube.ReplayRoom w (readings (H u).pub 0) := commonAt u ▸ room
  have fr (u : Fin (R+1)) : F.rows.frame=readings (H u).pub 0 := by
    rw [commonAt,publication.projection.shared]
    rfl
  have fieldsAt (u : Fin (R+1)) : CubeConstants.Fields pack (readings (H u).pub 0) ids (F.source z.1 u) :=
    (actual u).1 ▸ fields u
  have bounds (u : Fin (R+1)) := sa.signed_dictionary_addresses (roomAt u).primary space
  have loaded := writer.signedInstallOnRoute sa.cube template sa.id slots tableAt fieldsAt
    (fun u => (roomAt u).primary) (fun u => (bounds u).1) fr (bounds 0).2 values
  refine ⟨fun u => (actual u).1.symm,fun u => (actual u).2.1.symm,?_,?_,roomAt,tableAt,fr,?_,
    fun u => (loaded u).1,fun u => (loaded u).2.1,?_⟩
  · rw [publication.projection.shared]
    rfl
  · rw [publication.projection.shared]
    rfl
  · intro u
    rw [(actual u).1]
    exact scanner u
  · intro u
    refine ⟨((B raw).constants u).val.1,?_⟩
    exact runAt (actual u).1.symm (actual u).2.1.symm (actual u).2.2.symm ((B raw).constants u).property

/-- The returned writer and its installed constant deck on the recovered
ownership, with the same replayer and route. -/
theorem PreparationFrame.LookupPublication.replayedOwnership
    (common : ∀ u, readings (pub z.1 u) 0=publication.frame)
    (space : sa.after.packed ≤ 2^w) (values : CubeConstants.valueBound sa.id<2^w)
    (room : sa.cube.ReplayRoom w publication.frame)
    (scanner : ∀ u : Fin (R+1), sa.cube.ScannerWords (readings (pub z.1 u) 0) u.val decl.1.val
      (fun j => (F.group j).val) (readings (pub z.1 u)) (F.source z.1 u) decl.2)
    (fields : ∀ u, CubeConstants.Fields pack (readings (pub z.1 u) 0) ids (F.source z.1 u)) :
    ∃ (H : Fin (R+1) → TeamHistory w)
      (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner F.origin F.stride
        H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
      SharedWriters f F.rows (F.source z.1) ∧ f.receivedRows F.rows F.group=(raw).val ∧
      OwnedHandoff f F.rows (F.source z.1) sa.cube decl F.group template sa.id slots family := by
  obtain ⟨H,f,_,_,writer,_,_,rows,handoff⟩ :=
    publication.replayedOwnershipFull sa fixed S F B q template common space values room scanner fields
  exact ⟨H,f,writer,rows,handoff⟩

/-- A returned transmission carrying the proposed shared route and passing
its physically installed dictionary to the specified family of owned scans. -/
def PreparationFrame.ReturnedOwnershipAt (origin : HeaderExterior L header)
    (exterior : Exterior R r link → Bool) (template₀ : Frame) (count : ℕ)
    (v : NativeAssignments.Routed (b:=sa.cube.b) (s:=sa.cube.s) owners)
    (run : TeamRows.Returns (Fin (R+1)) sa.cube w) : Prop :=
  ∃ (H : Fin (R+1) → TeamHistory w)
    (f : ReturnedDelivery G pin exterior L F.dataDir F.privatePlacement F.livePlacement F.cellOwner F.origin F.stride
      H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
    SharedWriters f F.rows (F.source origin) ∧ f.receivedRows F.rows F.group=(Routed.encode owners v).shared ∧
    OwnedHandoff f F.rows (F.source origin) sa.cube decl F.group template₀ sa.id count run ∧
    ObservedOwned sa.cube decl F.group run owners (f.receivedRows F.rows F.group) v

/-- The delivery and the ownership readback arise on the same replay and
the same installer. Its full public rows and owned route are both retained. -/
theorem PreparationFrame.LookupPublication.replayedOwnershipAt
    (common : ∀ u, readings (pub z.1 u) 0=publication.frame)
    (space : sa.after.packed ≤ 2^w) (values : CubeConstants.valueBound sa.id<2^w)
    (room : sa.cube.ReplayRoom w publication.frame)
    (words : ∀ u : Fin (R+1), SharedCubeWords sa decl F.group u.val (readings (pub z.1 u)) (F.source z.1 u) entries)
    (groups : F.group=owners q.val.val.1) : F.ReturnedOwnershipAt sa z.1 z.1.val template slots q.val.val family := by
  obtain ⟨H,f,writes,rows,pass⟩ := publication.replayedOwnership sa fixed S F B q template
    common space values room (fun u => (words u).scanner) (fun u => (words u).fields template)
  exact ⟨H,f,writes,rows,pass,F.replay_observed_owned sa fixed S B q template slots f writes rows pass groups⟩

/-- Complete the frozen startup's lookup input using the decoded source
delivery and the table fields of its native schedule. The resulting lookup
reuses the given local boot and the installed arena. -/
noncomputable def PreparationFrame.LookupStartup.withOwnership {u : Fin (R+1)}
    (boot : F.LookupStartup sa fixed S q u)
    (common : ∀ v, readings (pub z.1 v) 0=boot.publication.frame)
    (values : CubeConstants.valueBound sa.id<2^w) (room : sa.cube.ReplayRoom w boot.publication.frame)
    (scanner : ∀ v : Fin (R+1), sa.cube.ScannerWords (readings (pub z.1 v) 0) v.val decl.1.val
      (fun j => (F.group j).val) (readings (pub z.1 v)) (F.source z.1 v) decl.2)
    (fields : ∀ v, CubeConstants.Fields pack (readings (pub z.1 v) 0) ids (F.source z.1 v))
    (groups : F.group=owners q.val.val.1) : F.BootLookupAt sa fixed S B q u := by
  let e := boot.publication.replayedOwnership sa fixed S F B q template common boot.room values room scanner fields
  exact ⟨boot,template,_,e.choose,e.choose_spec.choose,e.choose_spec.choose_spec.1,
    e.choose_spec.choose_spec.2.1,e.choose_spec.choose_spec.2.2,groups⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReturnedSourceExterior.lean
section

/-! # The exact exterior and publication frame indexed by a returned owner -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Scatter Scatter.Assignment SignedPrep TeamRows Tally
open DiagonalTallyPacketEmit CellMacro.Generator JointHeader ProcessorSlots SignedTaskArena FiniteEvaluator

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} (sa : SignedTaskArena.Layout) {decl : LengthDeclaration sa.cube.n sa.cube.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w}
    {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks →
      Selector sa.cube.n sa.cube.K sa.cube.h) → Fin sa.cube.header.d → Fin (R+1)}
    (F : PreparationFrame G L sa.cube decl header pin pub mac reg mem)

variable {sa F}
/-- The writer's source exterior is indexed by the returned ownership
itself, before any independent report or cube consistency test. -/
def PreparationFrame.ReturnedOwnershipAt.sourceExterior {origin : HeaderExterior L header}
    {x : Exterior R r link → Bool} {template : DiagonalTallyPacketEmit.Frame} {count : ℕ}
    {v : NativeAssignments.Routed (b:=sa.cube.b) (s:=sa.cube.s) owners}
    {before : TeamRows.Returns (Fin (R+1)) sa.cube w} (_receipt : F.ReturnedOwnershipAt sa origin x template count v before) :
    HeaderExterior L header := origin

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalAdmittedReturnedOwner.lean
section

/-! # A returned ownership receipt from the actual admitted pinned writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Scatter Scatter.Assignment SignedPrep TeamRows Tally
open DiagonalTallyPacketEmit CellMacro.Generator JointHeader ProcessorSlots SignedTaskArena FiniteEvaluator

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} (sa : SignedTaskArena.Layout) {decl : LengthDeclaration sa.cube.n sa.cube.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w}
    {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks →
      Selector sa.cube.n sa.cube.K sa.cube.h) → Fin sa.cube.header.d → Fin (R+1)}
    (F : PreparationFrame G L sa.cube decl header pin pub mac reg mem)

/-- Recover the native receipt on the original exterior, with the exact routed shared words. -/
theorem PreparationFrame.OwnedRouteOn.returned (template : DiagonalTallyPacketEmit.Frame) (count : ℕ)
    (raw : SharedWords sa.cube decl) (q : Matching sa.cube owners decl raw.val)
    (run : TeamRows.Returns (Fin (R+1)) sa.cube w) (ext : Exterior R r link → Bool)
    (same : ext=(F.replay fixed raw).1.val)
    (issued : F.OwnedRouteOn fixed sa.id owners template count raw q run) :
    F.ReturnedOwnershipAt sa (F.replay fixed raw).1 ext template count q.val run := by
  subst ext
  obtain ⟨H,f,_,_,writer,_,_,rows,handoff,observed⟩ := issued
  exact ⟨H,f,writer,rows.trans q.property.2.symm,handoff,observed⟩

end TeamContraction

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports
open FiniteEvaluator SignedTaskArena Scatter.Assignment

variable {R r t d link inner n w reserve dim tally : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (live : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
    (hw : 0<w) (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (sa : SignedTaskArena.Layout)
local_atom "cap" => declarationCap sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.s
variable (width : L.header=PositiveFields.width reserve sa.cube.n sa.cube.header.d
      (declarationCap sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.s) (R+1) dim tally)
    {gen : Fragment IO}
    (U : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w)
    (ib hb sb : Fin (R+1) → ℕ)
    (pinWidth : ∀ x u, (U x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)
    (owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks → Selector sa.cube.n sa.cube.K sa.cube.h) → Fin sa.cube.header.d → Fin (R+1))
    (S : SourceReports sa.cube owners) (rawPin : Fin d → Bool)
    (profile : Fin reserve → Bool) (claim : Fin ((R+1)*dim*tally) → Bool)

local_atom "Fields" => PositiveFields reserve sa.cube.n sa.cube.header.d cap (R+1) dim tally
local notation3 (prettyPrint := false) "p(" c ")" => (⟨profile,c,claim⟩ : Fields)
local_atom "head" => fun c : RawBroadcast sa.cube => (p(c)).bits
local_atom "headers" => positiveExteriorFieldsEquiv G args live L fixed hw size base fit width
variable (wire : RawBroadcast sa.cube → WireLayout (R+1) r link) (extent : ∀ c, (wire c).header=L.header)
local notation3 (prettyPrint := false) "extentEquiv(" c ")" =>
  HeaderExterior.changeLayout L (wire c) (extent c) (p(c)).bits
local notation3 (prettyPrint := false) "team(" c "," ext "," u ")" => U ((headers).symm ⟨p(c),(extentEquiv(c)).symm ext⟩) u
local notation3 (prettyPrint := false) "afterPin(" c "," ext "," u ")" => (team(c,ext,u)).pins
  ((Equiv.arrowCongr (finCongr (pinWidth ((headers).symm ⟨p(c),(extentEquiv(c)).symm ext⟩) u).symm) (Equiv.refl Bool))
    ((G.jointGuess ib hb sb).symm rawPin u))
local_atom "pubAt" => fun (c : RawBroadcast sa.cube) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => (team(c,ext,u)).pub
local_atom "macAt" => fun (c : RawBroadcast sa.cube) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => CompactMachine.install gen n (team(c,ext,u)).routines
local_atom "regAt" => fun (c : RawBroadcast sa.cube) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => (afterPin(c,ext,u)).val.2.1
local_atom "memAt" => fun (c : RawBroadcast sa.cube) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => (afterPin(c,ext,u)).val.2.2
local notation3 (prettyPrint := false) "runs(" c ")" => ((ext : HeaderExterior L (p(c)).bits) ×
  pinnedPreps G args live U ib hb sb pinWidth sa.id ((headers).symm ⟨p(c),ext⟩) rawPin)

set_option maxHeartbeats 1000000 in
/-- The admitted frame's observed builder suffices for the returned owner at this native prefix.
The exterior is the one on the source of the actual pinned equivalence. -/
theorem routedPinnedPreparations_returnedObserved
    (allowed : RawBroadcast sa.cube → Prop)
    (checked : ∀ c, runs(c) → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b:=sa.cube.b) (s:=sa.cube.s) owners, allowed (routeBroadcast sa.cube owners q).val)
    (frames : ∀ c : CheckedBroadcast sa.cube, allowed c.val → PreparationFrame G (wire c.val) sa.cube (decodedBroadcast sa.cube c.val)
      (p(c.val)).bits live (pubAt c.val) (macAt c.val) (regAt c.val) (memAt c.val))
    (builders : ∀ (c : CheckedBroadcast sa.cube) (a : allowed c.val), (frames c a).Builders fixed sa.id owners)
    (source : ∀ (c : CheckedBroadcast sa.cube) (a : allowed c.val), (frames c a).SourceAgreement fixed S (builders c a))
    (template : DiagonalTallyPacketEmit.Frame) (count : ℕ)
    (observed : ∀ c (a : allowed c.val), (frames c a).ObservedBuilders fixed sa.id owners template count (builders c a))
    (q : {v : NativeAssignments.Routed (b:=sa.cube.b) (s:=sa.cube.s) owners // S.pins v}) (reports : S.actual q.val) :
    let E := routedPinnedPreparations G args live L fixed hw size base fit sa.cube width U ib hb sb pinWidth sa.id owners
      S rawPin profile claim wire extent allowed checked honest frames builders source
    let full := E.symm ⟨q,reports⟩
    let c := routeBroadcast sa.cube owners q.val
    let f := frames c (honest q.val)
    let raw := declaredWords sa.cube owners (decodedBroadcast sa.cube c.val) ⟨q.val,(decoded_routeBroadcast sa.cube owners q.val).symm⟩
    let origin := (f.replay fixed raw).1
    f.ReturnedOwnershipAt sa origin full.2.1.val template count q.val
      (pinnedOwnedHistory G args live L fixed hw size base fit sa.cube width U ib hb sb pinWidth sa.id rawPin profile claim full) := by
  intro E full c f raw origin
  let selected : Matching sa.cube owners (decodedBroadcast sa.cube c.val) raw.val :=
    ⟨q.val,(decoded_routeBroadcast sa.cube owners q.val).symm,rfl⟩
  have eqExt : full.2.1.val=origin.val := (routedPinnedPreparations_inverse G args live L fixed hw size base fit sa.cube
    width U ib hb sb pinWidth sa.id owners S rawPin profile claim wire extent allowed checked honest frames builders source
    q reports).2.trans (f.replay_exterior fixed raw).symm
  apply PreparationFrame.OwnedRouteOn.returned sa fixed f template count raw selected _ _ eqExt
  exact routedPinnedPreparations_observed G args live L fixed hw size base fit sa.cube width U ib hb sb pinWidth sa.id
    owners S rawPin profile claim wire extent allowed checked honest frames builders source template count observed q reports

variable {G args live L fixed hw size base fit sa width U ib hb sb pinWidth owners S rawPin profile claim}
variable {allowed : RawBroadcast sa.cube → Prop} {template : DiagonalTallyPacketEmit.Frame} {count : ℕ}

/-- Evaluate this very candidate's stored observation on the source reconstructed by its own route equivalence. -/
theorem AdmittedPinnedFrames.returnedOwner
    (candidates : AdmittedPinnedFrames G args live L fixed hw size base fit sa.cube width U ib hb sb pinWidth
      sa.id owners S rawPin profile claim allowed template count)
    (checked : ∀ c, runs(c) → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b:=sa.cube.b) (s:=sa.cube.s) owners,
      allowed (routeBroadcast sa.cube owners q).val)
    (q : {v : NativeAssignments.Routed (b:=sa.cube.b) (s:=sa.cube.s) owners // S.pins v}) (reports : S.actual q.val) :
    let E := candidates.preparations G args live L fixed hw size base fit sa.cube width U ib hb sb pinWidth sa.id owners
      S rawPin profile claim allowed template count checked honest
    let full := E.symm ⟨q,reports⟩
    let c := routeBroadcast sa.cube owners q.val
    let f := candidates.frame c (honest q.val)
    let raw := declaredWords sa.cube owners (decodedBroadcast sa.cube c.val) ⟨q.val,(decoded_routeBroadcast sa.cube owners q.val).symm⟩
    let origin := (f.replay fixed raw).1
    f.ReturnedOwnershipAt sa origin full.2.1.val template count q.val
      (pinnedOwnedHistory G args live L fixed hw size base fit sa.cube width U ib hb sb pinWidth sa.id rawPin profile claim full) :=
  routedPinnedPreparations_returnedObserved G args live L fixed hw size base fit sa width U
    ib hb sb pinWidth owners S rawPin profile claim candidates.wire candidates.extent allowed checked honest candidates.frame
    candidates.builder candidates.source template count candidates.observed q reports

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalOriginalAdmittedObservation.lean
section

/-! # The full original writer and its observed ownership scan -/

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
variable (wire : RawBroadcast ar → WireLayout (R+1) r link) (extent : ∀ c, (wire c).header=L.header)
local notation3 (prettyPrint := false) "extentEquiv(" c ")" =>
  HeaderExterior.changeLayout L (wire c) (extent c) (p(c)).bits
local notation3 (prettyPrint := false) "team(" c "," ext "," u ")" => U ((headers).symm ⟨p(c),(extentEquiv(c)).symm ext⟩) u
local notation3 (prettyPrint := false) "afterPin(" c "," ext "," u ")" => (team(c,ext,u)).pins
  ((Equiv.arrowCongr (finCongr (pinWidth ((headers).symm ⟨p(c),(extentEquiv(c)).symm ext⟩) u).symm) (Equiv.refl Bool))
    ((G.jointGuess ib hb sb).symm rawPin u))
local_atom "pubAt" => fun (c : RawBroadcast ar) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => (team(c,ext,u)).pub
local_atom "macAt" => fun (c : RawBroadcast ar) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => CompactMachine.install gen n (team(c,ext,u)).routines
local_atom "regAt" => fun (c : RawBroadcast ar) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => (afterPin(c,ext,u)).val.2.1
local_atom "memAt" => fun (c : RawBroadcast ar) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => (afterPin(c,ext,u)).val.2.2
local notation3 (prettyPrint := false) "runs(" c ")" => ((ext : HeaderExterior L (p(c)).bits) ×
  pinnedPreps G args live U ib hb sb pinWidth id ((headers).symm ⟨p(c),ext⟩) rawPin)


variable {G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners S rawPin profile claim}
variable {allowed : RawBroadcast ar → Prop} {template : DiagonalTallyPacketEmit.Frame} {count : ℕ}

/-- The complete writer, including its stored row and substitution array,
on the original preparation inverse of the admitted frames. -/
theorem AdmittedPinnedFrames.originalObservation
    (candidates : AdmittedPinnedFrames G args live L fixed hw size base fit ar width U ib hb sb pinWidth
      id owners S rawPin profile claim allowed template count)
    (checked : ∀ c, runs(c) → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners,
      allowed (routeBroadcast ar owners q).val)
    (q : {v : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners // S.pins v}) (reports : S.actual q.val) :
    let E := candidates.preparations G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners
      S rawPin profile claim allowed template count checked honest
    let full := E.symm ⟨q,reports⟩
    let c := routeBroadcast ar owners q.val
    let f := candidates.frame c (honest q.val)
    let raw := declaredWords ar owners (decodedBroadcast ar c.val) ⟨q.val,(decoded_routeBroadcast ar owners q.val).symm⟩
    let selected : Matching ar owners (decodedBroadcast ar c.val) raw.val :=
      ⟨q.val,(decoded_routeBroadcast ar owners q.val).symm,rfl⟩
    f.OwnedRouteOn fixed id owners template count raw selected
      (pinnedOwnedHistory G args live L fixed hw size base fit ar width U ib hb sb pinWidth id rawPin profile claim
        full) :=
  routedPinnedPreparations_observed G args live L fixed hw size base fit ar width U ib hb sb pinWidth
    id owners S rawPin profile claim candidates.wire candidates.extent allowed checked honest candidates.frame
    candidates.builder candidates.source template count candidates.observed q reports

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalRoutedBareOwnerHistory.lean
section

/-! # The reconstructed exterior and owner scan on the literal issued native prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open Cube.Physical RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve dim tally : ℕ} {ar : CubeArena.Layout}
    {Edge Hist : Type} (gen : Fragment IO) (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve ar.n ar.header.d (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s) (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)

local_atom "Fields" => PositiveFields reserve ar.n ar.header.d (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s) (R+1) dim tally
local_atom "U" => fun x u => (B x u).start
local_atom "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)
local_atom "active" => PinStart.preCallSupport U id
local_atom "ib" => fun u => (args u).ibase
local_atom "hb" => fun u => (args u).hbase
local_atom "sb" => fun u => (args u).starbase
local_atom "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local_atom "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : RawBroadcast ar,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
variable {gen id G pub reg pin L headerWidth code args fixed hw size base fit B}
local_atom "FieldsAt" => PreparedFields (Fin d → Bool) Hist
  (Fin ((R+1)*dim*tally) → Bool) Route Report

/-- The pinned preparation and issued bare tuple carry the identical exterior and full
joint native owner history. This also applies to empty teams. -/
theorem routedBareTuple_owner_observation (f : FieldsAt) :
    let z := routedBareTuple routed f
    let source := (routed f.1 f.2.1 f.2.2.2.1).symm ⟨f.2.2.1,f.2.2.2.2⟩
    z.1.val=source.2.1.val ∧
      PinStart.ownedVisits (ar:=ar) (fun u => (B z.1 u).start) z.2 =
        pinnedOwnedHistory G args pin L fixed hw size base fit ar headerWidth U ib hb sb guess id f.1
          (code f.2.1) f.2.2.2.1 source := by
  constructor <;> rfl

end TeamContraction.ProcessorSlots.BootedPinStart

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Scatter Scatter.Assignment SignedPrep TeamRows Tally
open DiagonalTallyPacketEmit CellMacro.Generator JointHeader ProcessorSlots SignedTaskArena FiniteEvaluator

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} (sa : SignedTaskArena.Layout) {decl : LengthDeclaration sa.cube.n sa.cube.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w}
    {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks →
      Selector sa.cube.n sa.cube.K sa.cube.h) → Fin sa.cube.header.d → Fin (R+1)}
    (F : PreparationFrame G L sa.cube decl header pin pub mac reg mem)

variable {sa F}
theorem PreparationFrame.ReturnedOwnershipAt.onOriginal {origin : HeaderExterior L header}
    {x y : Exterior R r link → Bool} {template : DiagonalTallyPacketEmit.Frame} {count : ℕ}
    {v : NativeAssignments.Routed (b:=sa.cube.b) (s:=sa.cube.s) owners}
    {before after : TeamRows.Returns (Fin (R+1)) sa.cube w}
    (real : F.ReturnedOwnershipAt sa origin x template count v before) (same : y=x ∧ after=before) :
    F.ReturnedOwnershipAt sa origin y template count v after := by
  obtain ⟨rfl,rfl⟩ := same
  exact real

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPublishedOriginalCut.lean
section

/-! # Reading the original frozen publication and boot from the reached source cut -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator ProcessorSlots

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    (sa : SignedTaskArena.Layout)
    {decl : LengthDeclaration sa.cube.n sa.cube.header.d} {group : Fin sa.cube.header.d → Fin (R+1)}
    {owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks → Selector sa.cube.n sa.cube.K sa.cube.h) →
      Fin sa.cube.header.d → Fin (R+1)} {template : Frame} {rows : ℕ}

open CellMacro.Generator RoutingISA.CompactMachine RoutingISA.Evaluator RoutingISA.Pins JointHeader SignedTaskArena
open PackedHistoryCircuit

variable {pub : Fin (R+1) → Arg → Word w}
  {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
  (B : (u : Fin (R+1)) → BootedPinStart SparseExterior.driver G pub reg args pin ext u)
  (active : (u : Fin (R+1)) → (B u).start.Prefix sa.id) (u : Fin (R+1))
local_atom "history" => PinStart.ownedVisits (ar:=sa.cube) (fun t => (B t).start) active
local_atom "V" => PinStart.visits sa.id (fun t => (B t).start) (active u)
local_atom "afterPin" => ((B u).pins (active u).1).val.2
set_option maxRecDepth 7500
set_option maxHeartbeats 2200000


variable {exteriorHeader : List Bool}
    {publicAt : HeaderExterior L exteriorHeader → Fin (R+1) → Arg → Word w}
    {macAt : HeaderExterior L exteriorHeader → Fin (R+1) → TeamOpcode.Macros w 8}
    {regsAt : HeaderExterior L exteriorHeader → Fin (R+1) → Bank w}
    {memAt : HeaderExterior L exteriorHeader → Fin (R+1) → Memory w}
    (F : PreparationFrame G L sa.cube decl exteriorHeader pin publicAt macAt regsAt memAt)


open Crossing BorderVNP.Packing BorderVNP.Packing.RoutingOutputs RoutingISA.LocalRow

local_atom "machine" => install SparseExterior.driver n (B u).start.routines

/-- Recover the source reader and subtotal from the original geometry
residence and directory return. The same return also contains all signed
boot-pointer fields consumed by the selected writer. -/
theorem PreparationFrame.ReturnedOwnershipAt.publishedBanks
    {v : NativeAssignments.Routed (b:=sa.cube.b) (s:=sa.cube.s) owners}
    (origin : HeaderExterior L exteriorHeader)
    (atOwned : F.ReturnedOwnershipAt sa origin ext template rows v history)
    (A : StartupArena) {entries indices res side blocks hdrCap digits : ℕ}
    (p : PositiveFields res side blocks hdrCap sa.cube.teams sa.dim digits)
    (copies : entries*w≤A.copied) (index : indices≤A.count)
    (posI : (args u).ibase=A.ibase) (posH : (args u).hbase=A.hbase) (frame : (pub u 0).val=A.frame)
    (size : A.header=PositiveFields.width res side blocks hdrCap sa.cube.teams sa.dim digits)
    (seed : HeaderSeed sa p (pub u) (rawAddress A res side blocks hdrCap) u.val (B u).memory)
    (index₀ : Fin A.teams) (slot : ℕ) (reference : ReferencePacket w d) (copy : BroadcastFrame)
    (advice : AdviceLayout) (fields : Pins.ProcessorFields (A.operands index₀ slot reference).layout)
    (header : List Bool)
    (sameLayout : (A.operands index₀ slot reference).layout =
      G.pinLayout u (args u).ibase (args u).hbase (args u).starbase)
    {geo : Memory w}
    (resident : BootResidence (F:=fields) A index₀ slot reference copy advice (pub u)
      (install SparseExterior.driver n (B u).start.routines)
      header (processorMemory (G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase) w)
      (reg u) (active u).1 geo)
    (dest gap : ℕ) (above : A.next ≤ dest) (secondary : A.next ≤ sa.cube.header.header)
    {D ports : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin sa.cube.cells) (edgeID : N.Edge ↪ Fin sa.cube.cables)
    (portID : P ↪ Fin ports) (original : Fin F.dataDir.entries → N.Site)
    (live : (Fin F.dataDir.teams × Fin F.dataDir.sites) ↪ P) (preRegs : Bank w) (usedPin profCost : ℕ)
    (sources : PublishedPin sa F.dataDir N cell edgeID portID original live A index₀ slot reference dest gap copy header
      fields (pub u) machine (active u).1 afterPin.1 afterPin.2 preRegs geo usedPin profCost)
    (epoch : Returns epochPlacement (pub u) machine afterPin.1 afterPin.2)
    (published : Returns Directory.ISA.program (pub u) machine epoch.val.2.1 epoch.val.2.2)
    {s z : Bank w} {after : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory sa.cube.n (Tally.selectorWidth sa.cube.n sa.cube.K sa.cube.h) (pub u) machine s
      published.val.2.2 es z after)
    (written : ReturnedWriters sa.cube F.dataDir F.privatePlacement F.livePlacement F.cellOwner decl F.group
      (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u)) W)
    (source : F.source origin u=readings W.sharedInput) :
    (ReaderKept A entries indices (B u).memory afterPin.2 (V).owned.val.2.2 ∧
      HeaderSeed sa p (pub u) (rawAddress A res side blocks hdrCap) u.val (V).owned.val.2.2) ∧
      BootPins (pub u) copy reference.extension header published.val.2.2 := by
  have image := PublishedPin.actual_readback sa F.dataDir N cell edgeID portID original live A index₀ slot reference
    dest gap copy header fields (pub u) machine (active u).1 afterPin.1 afterPin.2 preRegs geo usedPin profCost
    sources epoch published
  have low := BootedPinStart.protected_low_after_residence B u A index₀ slot reference copy advice fields
    header sameLayout (active u).1 resident
  obtain ⟨_,_,writer,_,handoff,observed⟩ := atOwned
  let mid := epoch.val.2.2
  let layout := privateLayout A.frame dest sa.cube.cables sa.cube.cells F.dataDir.entries F.dataDir.description gap
  let tables := bases dest sa.cube.cables sa.cube.cells F.dataDir.entries
  let issued := F.dataDir.directory (Directory.ISA.placement (readings mid) layout.raw)
    (Directory.ISA.placement (readings mid) tables.livePairs)
  have native {initial : Memory w} (produced : initial=Directory.ISA.publish mid A.frame A.next issued)
      (writ : WriterHistory sa.cube.n (Tally.selectorWidth sa.cube.n sa.cube.K sa.cube.h) (pub u)
        machine s initial es z after)
      (ok : ReturnedWriters sa.cube F.dataDir F.privatePlacement F.livePlacement F.cellOwner decl F.group
        (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u)) writ)
      (start : F.source origin u=readings writ.sharedInput) :
      ReaderKept A entries indices (B u).memory afterPin.2 (V).owned.val.2.2 ∧
        HeaderSeed sa p (pub u) (rawAddress A res side blocks hdrCap) u.val (V).owned.val.2.2 := by
    subst initial
    exact writer.banks_on_original_low sa B active u (F.frame origin) handoff observed A p copies index
      posI posH frame size seed low above issued mid image.2.1 writ ok start secondary
  exact ⟨native image.1 W written source,image.2.2.2⟩

/-- Original signed setup for interpreting each independently observed
published pin at the indicated destination. -/
abbrev BootedPinStart.PublishedSourceReadback (A : StartupArena)
    {res side blocks cap digits : ℕ} (p : PositiveFields res side blocks cap sa.cube.teams sa.dim digits)
    (dest entries indices : ℕ) : Prop :=
  ∀ {wire : WireLayout (R+1) r link} {hdr : List Bool} {len : LengthDeclaration sa.cube.n sa.cube.header.d}
    {p₀ : HeaderExterior wire hdr → Fin (R+1) → Arg → Word w}
    {op₀ : HeaderExterior wire hdr → Fin (R+1) → TeamOpcode.Macros w 8}
    {r₀ : HeaderExterior wire hdr → Fin (R+1) → Bank w}
    {m₀ : HeaderExterior wire hdr → Fin (R+1) → Memory w}
    {who : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks → Selector sa.cube.n sa.cube.K sa.cube.h) →
      Fin sa.cube.header.d → Fin (R+1)}
    (frame : PreparationFrame G wire sa.cube len hdr pin p₀ op₀ r₀ m₀) (origin : HeaderExterior wire hdr)
    {proto : Frame} {amount : ℕ} {v : NativeAssignments.Routed (b:=sa.cube.b) (s:=sa.cube.s) who},
    frame.ReturnedOwnershipAt sa origin ext proto amount v history →
  ∀ (index₀ : Fin A.teams) (slot : ℕ) (reference : ReferencePacket w d) (copy : BroadcastFrame)
    (advice : AdviceLayout) (fields : Pins.ProcessorFields (A.operands index₀ slot reference).layout)
    (header : List Bool)
    (_sameLayout : (A.operands index₀ slot reference).layout =
      G.pinLayout u (args u).ibase (args u).hbase (args u).starbase)
    {geo : Memory w}
    (_resident : BootResidence (F:=fields) A index₀ slot reference copy advice (pub u)
      (install SparseExterior.driver n (B u).start.routines)
      header (processorMemory (G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase) w)
      (reg u) (active u).1 geo)
    (gap : ℕ)
    {D ports : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin sa.cube.cells) (edgeID : N.Edge ↪ Fin sa.cube.cables)
    (portID : P ↪ Fin ports) (original : Fin frame.dataDir.entries → N.Site)
    (live : (Fin frame.dataDir.teams × Fin frame.dataDir.sites) ↪ P) (preRegs : Bank w) (usedPin profCost : ℕ)
    (_sources : PublishedPin sa frame.dataDir N cell edgeID portID original live A index₀ slot reference dest gap copy header
      fields (pub u) machine (active u).1 afterPin.1 afterPin.2 preRegs geo usedPin profCost)
    (epoch : Returns epochPlacement (pub u) machine afterPin.1 afterPin.2)
    (published : Returns Directory.ISA.program (pub u) machine epoch.val.2.1 epoch.val.2.2)
    {s z : Bank w} {after : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory sa.cube.n (Tally.selectorWidth sa.cube.n sa.cube.K sa.cube.h) (pub u) machine s
      published.val.2.2 es z after)
    (_written : ReturnedWriters sa.cube frame.dataDir frame.privatePlacement frame.livePlacement frame.cellOwner len frame.group
      (G.pinLayout u (frame.inputBase u) (frame.columnBase u) (frame.referenceBase u)) W)
    (_source : frame.source origin u=readings W.sharedInput),
    (ReaderKept A entries indices (B u).memory afterPin.2 (V).owned.val.2.2 ∧
      HeaderSeed sa p (pub u) (rawAddress A res side blocks cap) u.val (V).owned.val.2.2) ∧
      BootPins (pub u) copy reference.extension header published.val.2.2

/-- The genuine stored header and boot bounds give a readback on every
actual published route. Its full geometry is represented by the boot residence
carried along that execution. -/
theorem BootedPinStart.publishedReadbackFromBoot (A : StartupArena) {res side blocks hdrCap digits : ℕ}
    (p : PositiveFields res side blocks hdrCap sa.cube.teams sa.dim digits) (dest entries indices : ℕ)
    (copies : entries*w≤A.copied) (index : indices≤A.count)
    (posI : (args u).ibase=A.ibase) (posH : (args u).hbase=A.hbase) (frame : (pub u 0).val=A.frame)
    (size : A.header=PositiveFields.width res side blocks hdrCap sa.cube.teams sa.dim digits)
    (seed : HeaderSeed sa p (pub u) (rawAddress A res side blocks hdrCap) u.val (B u).memory)
    (above : A.next ≤ dest) (secondary : A.next ≤ sa.cube.header.header) :
    BootedPinStart.PublishedSourceReadback sa B active u A p dest entries indices := by
  intro wire hdr len p₀ op₀ r₀ m₀ who F origin proto amount v atOwned index₀ slot reference copy advice
    fields header sameLayout geo resident gap D ports P inst bits N cell edge port original live preRegs usedPin
    profCost sources epoch published s z after es W written source
  exact PreparationFrame.ReturnedOwnershipAt.publishedBanks sa B active u F origin atOwned A p copies index posI
    posH frame size seed index₀ slot reference copy advice fields header sameLayout resident dest gap above secondary
    N cell edge port original live preRegs usedPin profCost sources epoch published W written source

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPublishedPostInputs.lean
section

/-! # Simultaneous owned header, reader and source lookup on the selected public return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator ProcessorSlots

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    (sa : SignedTaskArena.Layout)
    {decl : LengthDeclaration sa.cube.n sa.cube.header.d} {group : Fin sa.cube.header.d → Fin (R+1)}
    {owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks → Selector sa.cube.n sa.cube.K sa.cube.h) →
      Fin sa.cube.header.d → Fin (R+1)} {template : Frame} {rows : ℕ}

open CellMacro.Generator RoutingISA.CompactMachine RoutingISA.Evaluator RoutingISA.Pins JointHeader SignedTaskArena
open PackedHistoryCircuit

variable {pub : Fin (R+1) → Arg → Word w}
  {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
  (B : (u : Fin (R+1)) → BootedPinStart SparseExterior.driver G pub reg args pin ext u)
  (active : (u : Fin (R+1)) → (B u).start.Prefix sa.id) (u : Fin (R+1))
local_atom "history" => PinStart.ownedVisits (ar:=sa.cube) (fun t => (B t).start) active
local_atom "V" => PinStart.visits sa.id (fun t => (B t).start) (active u)
local_atom "afterPin" => ((B u).pins (active u).1).val.2
set_option maxRecDepth 7500
set_option maxHeartbeats 2200000


variable {exteriorHeader : List Bool}
    {publicAt : HeaderExterior L exteriorHeader → Fin (R+1) → Arg → Word w}
    {macAt : HeaderExterior L exteriorHeader → Fin (R+1) → TeamOpcode.Macros w 8}
    {regsAt : HeaderExterior L exteriorHeader → Fin (R+1) → Bank w}
    {memAt : HeaderExterior L exteriorHeader → Fin (R+1) → Memory w}
    (F : PreparationFrame G L sa.cube decl exteriorHeader pin publicAt macAt regsAt memAt)


open Crossing BorderVNP.Packing BorderVNP.Packing.RoutingOutputs RoutingISA.LocalRow

local_atom "machine" => install SparseExterior.driver n (B u).start.routines

/-- All protected post operands use one selected preparation frame, its own
replayed origin and the identical emitted writer. The lookup is valid for
every subsequent gadget count on the actual local team. -/
theorem PreparationFrame.ReturnedOwnershipAt.postInputs
    {v : NativeAssignments.Routed (b:=sa.cube.b) (s:=sa.cube.s) owners}
    (origin : HeaderExterior L exteriorHeader)
    (owned : F.ReturnedOwnershipAt sa origin ext template rows v history)
    (A : StartupArena) {res side blocks hdrCap digits : ℕ}
    (p : PositiveFields res side blocks hdrCap sa.cube.teams sa.dim digits)
    (dest entries indices : ℕ)
    (read : BootedPinStart.PublishedSourceReadback sa B active u A p dest entries indices)
    (index₀ : Fin A.teams) (slot : ℕ) (reference : ReferencePacket w d) (copy : BroadcastFrame)
    (advice : AdviceLayout) (fields : Pins.ProcessorFields (A.operands index₀ slot reference).layout)
    (header : List Bool)
    (sameLayout : (A.operands index₀ slot reference).layout =
      G.pinLayout u (args u).ibase (args u).hbase (args u).starbase)
    {geo : Memory w}
    (resident : BootResidence (F:=fields) A index₀ slot reference copy advice (pub u)
      (install SparseExterior.driver n (B u).start.routines)
      header (processorMemory (G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase) w)
      (reg u) (active u).1 geo)
    (gap : ℕ)
    {D ports : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin sa.cube.cells) (edgeID : N.Edge ↪ Fin sa.cube.cables)
    (portID : P ↪ Fin ports) (original : Fin F.dataDir.entries → N.Site)
    (live : (Fin F.dataDir.teams × Fin F.dataDir.sites) ↪ P) (preRegs : Bank w) (usedPin profCost : ℕ)
    (sources : PublishedPin sa F.dataDir N cell edgeID portID original live A index₀ slot reference dest gap copy header
      fields (pub u) machine (active u).1 afterPin.1 afterPin.2 preRegs geo usedPin profCost)
    (epoch : Returns epochPlacement (pub u) machine afterPin.1 afterPin.2)
    (published : Returns Directory.ISA.program (pub u) machine epoch.val.2.1 epoch.val.2.2)
    {s z : Bank w} {after : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory sa.cube.n (Tally.selectorWidth sa.cube.n sa.cube.K sa.cube.h) (pub u) machine s
      published.val.2.2 es z after)
    (written : ReturnedWriters sa.cube F.dataDir F.privatePlacement F.livePlacement F.cellOwner decl F.group
      (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u)) W)
    (source : F.source origin u=readings W.sharedInput)
    (base : Fin 81 → Word w) (area cables cells raw team subtotal fresh slots gates outputs width off ell : ℕ)
    (literal : reference.extension=signedProfileExtension sa base F.dataDir area cables cells raw team subtotal
      fresh slots gates outputs width off ell)
    (room : sa.after.packed≤2^w) (head : (pub u 0).val+112 ≤ sa.cube.header.header) :
    (ReaderKept A entries indices (B u).memory afterPin.2 (V).owned.val.2.2 ∧
      HeaderSeed sa p (pub u) (rawAddress A res side blocks hdrCap) u.val (V).owned.val.2.2) ∧
      ∀ count, LookupPointers (sa.lookupFrame count) sa.after.ids (pub u 0).val (F.source origin u) := by
  obtain ⟨before,publishedBoot⟩ := read F origin owned index₀ slot reference copy advice fields header sameLayout
    resident gap N cell edgeID portID original live preRegs usedPin profCost sources epoch published W written source
  rw [literal] at publishedBoot
  refine ⟨before,fun count => ?_⟩
  rw [source]
  exact written.signed_lookup sa W base area cables cells raw team subtotal fresh slots gates outputs width off ell count
    publishedBoot room head

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalBareTupleReportCut.lean
section

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # The assigned report on the literal bare decoder return -/

namespace TeamContraction.ProcessorSlots.BootedPinStart

open Cube.Physical RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve dim tally : ℕ} {ar : CubeArena.Layout}
    {Edge Hist : Type} (gen : Fragment IO) (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve ar.n ar.header.d (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s) (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)

local_atom "Fields" => PositiveFields reserve ar.n ar.header.d (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s) (R+1) dim tally
local_atom "U" => fun x u => (B x u).start
local_atom "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)
local_atom "active" => PinStart.preCallSupport U id
local_atom "ib" => fun u => (args u).ibase
local_atom "hb" => fun u => (args u).hbase
local_atom "sb" => fun u => (args u).starbase
local_atom "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local_atom "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : RawBroadcast ar,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
variable {gen id G pub reg pin L headerWidth code args fixed hw size base fit B}
local_atom "FieldsAt" => PreparedFields (Fin d → Bool) Hist
  (Fin ((R+1)*dim*tally) → Bool) Route Report

open DiagonalTallyCellReports

/-- A cut on this pinned routed inverse belongs to precisely the native prefix reconstructed by
the bare decoder, including its original pin guesses and visited report bank. -/
theorem routedBareTuple_reportCut (f : FieldsAt) (u : Fin (R+1)) {l : ReportLayout}
    {cs : List (ReportCell l)} (rows : ReportAssignments cs)
    (cut : pinnedReportCutAt G args pin L fixed hw size base fit ar headerWidth U ib hb sb guess id
      f.1 (code f.2.1) f.2.2.2.1 ((routed f.1 f.2.1 f.2.2.2.1).symm ⟨f.2.2.1,f.2.2.2.2⟩) u rows) :
    let z := routedBareTuple routed f
    ∃ cur desc, Nonempty (ReportArgumentCut (((B z.1 u).start).visited (z.2 u)).reports rows cur desc) :=
  cut

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end
