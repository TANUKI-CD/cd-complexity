-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalCommonHeaderExtent
import OAI.Computability.BorderVNP.DiagonalOwnedReportReconstruction
import OAI.Computability.BorderVNP.CubeRouteCompletedPreparation
import OAI.Computability.BorderVNP.CubeScatterPaddingSetup
import OAI.Computability.BorderVNP.FiniteEvaluatorPublicFiber
import OAI.Computability.BorderVNP.FragmentDirectoryInputArena
import OAI.Computability.BorderVNP.DiagonalPinnedIssuedReportFrame
import OAI.Computability.BorderVNP.DiagonalExternalSewFieldRows
import OAI.Computability.BorderVNP.DiagonalReturnedClaimClock
import OAI.Computability.BorderVNP.CubeRouteScheduledGuard
import OAI.Computability.BorderVNP.FragmentTaskDirectoryFields
import OAI.Computability.BorderVNP.DiagonalRegisteredOwnerCoordinates
import OAI.Computability.BorderVNP.DiagonalTallySelectedOperands
import OAI.Computability.BorderVNP.PackedSparseArgumentControls

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalReturnedRouteState.lean
section

/-! # The returned route's named records, frames and destination rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube Physical Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {tab : TableLayout} {row : ℕ → TableRow} {pub : Fin (R+1) → Arg → Word w}
    {before : Fin (R+1) → Memory w} {dst ib hb sb : Fin (R+1) → ℕ}
    {guess : Fin (R+1) → ℕ → Bool}
    (input : SharedRoutePrepared G pin ext L D pp lp owner origin stride tab row pub before dst ib hb sb guess)
    (mac : Fin (R+1) → TeamOpcode.Macros w 8) (regs : Fin (R+1) → Bank w)
    (z : ∀ u, Returns route (pub u) (mac u) (regs u) (before u))
    {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}

include input in
/-- Keep the RAM, opcode library and register files of the very same
returning route when installing its delivered physical words. The row
decoder is evaluated on its actual destination memory. -/
theorem SharedRoutePrepared.ownedDelivery
    (emitted : ∀ u, g.Emitted (src u) (readings (before u))) (fitted : ∀ u, g.Fits w (src u))
    (records : tab.records=g.records) (count : tab.count=g.dataCount+g.groups.choose 2)
    (room : g.banks+g.stride*g.groups^2≤2^w) :
    ∃ (H : Fin (R+1) → TeamHistory w) (f : ReturnedDelivery G pin ext L D pp lp owner origin stride H
        (fun u => G.pinLayout u (ib u) (hb u) (sb u))),
      f.table=tab ∧ f.row=row ∧ f.before=(fun u => readings (before u)) ∧ SharedWriters f g src ∧
      (∀ u, (H u).pub=pub u ∧ (H u).macros=mac u ∧ (H u).history.val.2=(z u).val.2) ∧
      (∀ u, Pins.SubstitutionAt (G.pinLayout u (ib u) (hb u) (sb u)) (guess u) (H u).initial) ∧
      ∀ {a : ℕ} (group : Fin a → Fin (R+1)), f.receivedRows g group =
        readRouteRows row g group (fun u => (z u).val.2.2) := by
  obtain ⟨H,f,ft,fr,fb,real⟩ := exists_delivery_of_routes tab row pub mac regs before _ z
    input.allocated input.ordered input.rowFit input.teams input.widths input.base input.fields input.records
    dst ib hb sb input.frame input.fit input.capacity input.physical input.inputBefore input.written
  have writer : SharedWriters f g src :=
    ⟨fun u => fb ▸ emitted u,fitted,ft ▸ records,ft ▸ count,room⟩
  have pinned (u : Fin (R+1)) :
      Pins.SubstitutionAt (G.pinLayout u (ib u) (hb u) (sb u)) (guess u) (H u).initial := by
    intro j hj
    change j < (G.pinLayout u (ib u) (hb u) (sb u)).count at hj
    have bound := input.subBefore u
    have same := (real u).2.2.1.before_records input.ordered (by omega : ib u+j < tab.records)
    exact (Fin.ext same).trans (input.substituted u j hj)
  refine ⟨H,f,ft,fr,fb,writer,fun u => ⟨(real u).2.2.2.2.1,(real u).2.2.2.2.2.1,(real u).1⟩,pinned,?_⟩
  intro a group
  funext i
  simp only [ReturnedDelivery.receivedRows,readRouteRows,sharedIndex,fr,
    show (H (group i.val.1)).history.val.2.2=(z (group i.val.1)).val.2.2 from congrArg Prod.snd (real _).1]

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReplayPhysicalRows.lean
section

/-! # Canonical delivery of a length-correct shared word on the replayed exterior -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    (F : PreparationFrame G L ar decl header pin pub mac reg mem) (raw : SharedWords ar decl)

local_atom "z" => F.replay fixed raw
local_atom "callMem" => fun u => (F.schedule z.1 u).val.2.2
local_atom "callReg" => fun u => (F.schedule z.1 u).val.2.1

/-- Read the same original shared bits after replaying the real route at
the reconstructed exterior, including all choices made by co-owned rows. -/
theorem PreparationFrame.replay_receivedRows :
    readRouteRows F.row F.rows F.group (fun u => (z.2 u).val.2.2) = raw.val := by
  let E := exteriorNativeRoutesEquiv G L F.tab F.row F.dataDir F.privatePlacement F.livePlacement F.guess
    F.rows decl fixed header F.length pub mac (fun x u => (F.schedule x u).val.2.1)
    (fun x u => (F.schedule x u).val.2.2) F.initialized F.copies F.emitted F.fitted F.records F.count
    F.dataCount F.room F.frame
  exact congrArg Subtype.val (E.apply_symm_apply raw)

/-- The inverse pre-call route has a genuine delivered-row witness on its own
receiver. Its instruction operands, both final banks and all shared words
match the issued native returns before the constant table is installed. -/
theorem PreparationFrame.replayDelivery :
    ∃ (H : Fin (R+1) → TeamHistory w)
      (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner
        F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
      f.table=F.tab ∧ f.row=F.row ∧ SharedWriters f F.rows (F.source z.1) ∧
      (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) ∧
      (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
        (F.guess u) (H u).initial) ∧ f.receivedRows F.rows F.group=raw.val := by
  obtain ⟨H,f,tab,row,_,writer,endState,pinned,read⟩ :=
    (F.initialized z.1).ownedDelivery (mac z.1) callReg z.2
      (F.emitted z.1) (F.fitted z.1) F.records F.count F.room
  exact ⟨H,f,tab,row,writer,endState,pinned,(read F.group).trans (F.replay_receivedRows fixed raw)⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReplaySignedBuilder.lean
section

/-! # Using the physically returned cube and report builder on the same replay -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Physical.NativeAssignments Scatter

variable {R w : ℕ} {ar : CubeArena.Layout}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    {decl : LengthDeclaration ar.n ar.header.d} {raw : Symbols ar.header.d → List Bool}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {pub : Fin (R+1) → Arg → Word w}
    {mac : Fin (R+1) → TeamOpcode.Macros w 8} {bank : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}

/-- The routed return's selected host pins and all of its original ordered
report cells, prior to any choices of their private digits. -/
def DeliveredBuilder.matchesSource (B : DeliveredBuilder ar owners decl raw id pub mac bank mem) (S : SourceReports ar owners) : Prop :=
  (∀ q, B.pins q ↔ S.pins q.val) ∧ ∀ (q : Subtype B.pins) u, SameReportCells
    (B.localRows q u).cells (S.cells q.val.val u)

end RoutingISA.Evaluator.SignedPrep

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    (F : PreparationFrame G L ar decl header pin pub mac reg mem)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))

/-- Transfer a signed installed constant/owner/report scan from its original
native delivered words to the replay indices of the public packet. The true
delivery, substituted pins and final hardware banks are supplied here for
every physically admissible array, including the zero-valued ones. -/
noncomputable def PreparationFrame.buildersOnReturned
    (installAt : ∀ raw : SharedWords ar decl, let z := F.replay fixed raw
      ∀ (H : Fin (R+1) → TeamHistory w)
        (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner
          F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
        f.table=F.tab → f.row=F.row → SharedWriters f F.rows (F.source z.1) →
        (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) →
        (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
          (F.guess u) (H u).initial) → f.receivedRows F.rows F.group=raw.val →
        Nonempty (DeliveredBuilder ar owners decl (f.receivedRows F.rows F.group) id (fun u => (H u).pub)
          (fun u => (H u).macros) (fun u => (H u).history.val.2.1) (fun u => (H u).history.val.2.2))) :
    F.Builders fixed id owners := by
  intro raw
  apply Classical.choice
  obtain ⟨H,f,ft,fr,writer,actual,pinned,read⟩ := F.replayDelivery fixed raw
  let z := F.replay fixed raw
  obtain ⟨B⟩ := installAt raw H f ft fr writer actual pinned read
  have p : (fun u => (H u).pub)=pub z.1 := funext fun u => (actual u).1
  have op : (fun u => (H u).macros)=mac z.1 := funext fun u => (actual u).2.1
  have reg : (fun u => (H u).history.val.2.1)=fun u => (z.2 u).val.2.1 :=
    funext fun u => congrArg Prod.fst (actual u).2.2
  have word : (fun u => (H u).history.val.2.2)=fun u => (z.2 u).val.2.2 :=
    funext fun u => congrArg Prod.snd (actual u).2.2
  rw [read,p,op,reg,word] at B
  exact ⟨B⟩

/-- Choose the native builders and their agreement simultaneously. This
ensures the canonical host guard and source report inventory used in the
prefix equivalence are exactly those of the very same installed builder. -/
theorem PreparationFrame.sourceBuildersOnReturned (S : SourceReports ar owners)
    (installAt : ∀ raw : SharedWords ar decl, let z := F.replay fixed raw
      ∀ (H : Fin (R+1) → TeamHistory w)
        (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner
          F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
        f.table=F.tab → f.row=F.row → SharedWriters f F.rows (F.source z.1) →
        (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) →
        (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
          (F.guess u) (H u).initial) → f.receivedRows F.rows F.group=raw.val →
        ∃ B : DeliveredBuilder ar owners decl (f.receivedRows F.rows F.group) id (fun u => (H u).pub)
          (fun u => (H u).macros) (fun u => (H u).history.val.2.1) (fun u => (H u).history.val.2.2), B.matchesSource S) :
    ∃ B : F.Builders fixed id owners, F.SourceAgreement fixed S B := by
  classical
  have which (raw : SharedWords ar decl) : ∃ B : DeliveredBuilder ar owners decl raw.val id
      (pub (F.replay fixed raw).1) (mac (F.replay fixed raw).1)
      (fun u => ((F.replay fixed raw).2 u).val.2.1) (fun u => ((F.replay fixed raw).2 u).val.2.2),
      B.matchesSource S := by
    obtain ⟨H,f,ft,fr,writer,actual,pinned,read⟩ := F.replayDelivery fixed raw
    let z := F.replay fixed raw
    have packet := installAt raw H f ft fr writer actual pinned read
    have p : (fun u => (H u).pub)=pub z.1 := funext fun u => (actual u).1
    have op : (fun u => (H u).macros)=mac z.1 := funext fun u => (actual u).2.1
    have reg : (fun u => (H u).history.val.2.1)=fun u => (z.2 u).val.2.1 :=
      funext fun u => congrArg Prod.fst (actual u).2.2
    have word : (fun u => (H u).history.val.2.2)=fun u => (z.2 u).val.2.2 :=
      funext fun u => congrArg Prod.snd (actual u).2.2
    rw [read,p,op,reg,word] at packet
    exact packet
  choose B actual using which
  exact ⟨B,fun raw => (actual raw).1,fun raw => (actual raw).2⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalRoutedConstantInstall.lean
section

/-! # Installing the signed cube dictionary on the actual returned shared routes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube Physical DiagonalTallyPacketEmit
open private detOfUnsigned from OAI.Computability.BorderVNP.FiniteDiagonalCubeMeanPlan

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} (writer : SharedWriters f g src)
    (ar : CubeArena.Layout) (template : Frame) (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (count : ℕ)

local_atom "pack" => CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s
local_atom "ids" => CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s

include writer in
/-- The physical route copies all constant pointers through to the real
installer. Each actual installation is unique and preserves the published
four-array image with its own clock charge. The decoded values may be zero. -/
theorem SharedWriters.signedInstallOnRoute
    (physical : ∀ u, f.table=ar.table (readings (H u).pub 0) count)
    (initial : ∀ u, CubeConstants.Fields pack (readings (H u).pub 0) ids (src u))
    (low : ∀ u, readings (H u).pub 0+112 ≤ ar.header.header)
    (privateRegion : ∀ u, readings (H u).pub 0+112 ≤ ar.stop)
    (frame : ∀ u, g.frame=readings (H u).pub 0)
    (total : CubeConstants.arenaEnd ar.stop id < 2^w) (values : CubeConstants.valueBound id < 2^w) :
    ∀ u, let base := readings (H u).pub 0
      let before := (H u).history.val.2.2
      CubeConstants.Fits pack w base ids id ∧ CubeConstants.Fields pack base ids (readings before) ∧
      ∃! z : Returns (CubeConstants.install id) (H u).pub (H u).macros (H u).history.val.2.1 before,
        traceCost z.val.1 ≤ (CubeConstants.install id).slots ∧
          readings z.val.2.2 = CubeConstants.image pack ids id (readings before) := by
  intro u base before
  have fit := CubeConstants.inArena_fits template ar.stop base id (privateRegion u) total values
  have fields := writer.returned_constant_fields ar base count (physical u) (low u) (frame u) pack ids u (initial u)
  obtain ⟨es,s,m,h,cost,image⟩ := CubeConstants.install_run (H u).pub (H u).macros
    (H u).history.val.2.1 before pack ids id fit fields
  refine ⟨fit,fields,⟨(es,s,m),h⟩,⟨cost,image⟩,?_⟩
  intro z _
  obtain ⟨trace,reg,ram⟩ := z.property.unique_of_deterministic
    (detOfUnsigned _ (CubeConstants.install_unsigned id).1) h
  exact Subtype.ext (Prod.ext trace (Prod.ext reg ram))

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorSignedCubeDictionary.lean
section

/-! # Complete signed field cube histories from the actual returned transmission

Fix the exterior transmission and its decoded common rows. The signed
initializer and native team traversal run from the actual routing endpoint.
Their full return tuples are in bijection with the remaining private choices.
The task and lookup addresses include the genuine sparse fragment allocation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.Tally
open BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRows FiniteEvaluator RoutingISA RoutingISA.Transmission TeamContraction Routing
open VPVNP VPVNP.BurstRAM Diagonal.Layout DiagonalTallyPacketEmit
open scoped BigOperators Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R)
variable (header profile cells cables maxRows stride : ℕ)
variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
variable (params : SignedTaskArena.Parameters)
local_atom "ar" => planArena L R header profile cells cables maxRows stride
local_atom "sa" => signedPlanArena L R header profile cells cables maxRows stride table params
local_atom "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local_atom "group" => V.owners R (Sigma.fst (Prod.fst raw))
local_atom "number" => Fin.val ∘ group
local_atom "decl" => Assignment.Routed.trueDeclaration L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local_atom "enc" => nativeWordsEquiv L.bitWidth L.supply (Sigma.fst (Prod.fst raw)) axis group
local_atom "fresh" => CubeArena.Layout.stop ar
local_atom "ptr" => CubeConstants.idBase fresh L.dimension L.bitWidth L.copies L.alternatives L.supply
local_atom "packet" => CubeHeaderInstall.Inputs.packetBase (CubeArena.Layout.header ar)
local_atom "single" => CubeArena.Layout.singleBank ar

variable {r t d link inner n : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {dir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin sendStride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {delivery : ReturnedDelivery G pin ext wire dir pp lp owner origin sendStride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
local_atom "pub" => fun u : Fin (R+1) => TeamHistory.pub (H u)
local_atom "mac" => fun u : Fin (R+1) => TeamHistory.macros (H u)
local_atom "regs" => fun u : Fin (R+1) => Prod.fst (Prod.snd (Subtype.val (TeamHistory.history (H u))))
local_atom "original" => fun u : Fin (R+1) => Prod.snd (Prod.snd (Subtype.val (TeamHistory.history (H u))))

set_option maxHeartbeats 1600000 in
/-- All physical installer and owned-group paths on the observed exterior
and true signed allocation are represented exactly once. Their final lookup
operands and entire field product correspond to their recovered raw term. -/
theorem signed_route_dictionary
    (writer : SharedWriters delivery g src)
    (symbols : SymbolFrame g (src anchor) L.blocks L.alternatives L.copies decl group)
    (emits : sharedWords decl (Assignment.Routed.physicalShared (V.owners R) raw.1) = delivery.receivedRows g group)
    (count : ℕ) (offsets control : Fin (R+1) → ℕ)
    (banks : g.banks=(ar).pairBase) (spacing : g.stride=(ar).pairStride)
    (tab : ∀ u, delivery.table=(ar).table (readings ((pub) u) 0) count) (frame : ∀ u, g.frame=readings ((pub) u) 0)
    (room : ∀ u, (ar).ReplayRoom w (readings ((pub) u) 0))
    (scanner : ∀ u, (ar).ScannerWords (readings ((pub) u) 0) u.val (axis).val number (readings ((pub) u)) (src u) (decl).2)
    (pointers : ∀ u, LookupPointers ((sa).lookupFrame (V.teamPairs R raw u).length) (sa).after.ids
      (readings ((pub) u) 0) (src u))
    (fields : ∀ u, let f := (sa).lookupFrame (V.teamPairs R raw u).length
      CubeConstants.Fields (CubeConstants.inArena f fresh L.dimension L.bitWidth L.copies L.alternatives L.supply)
        (readings ((pub) u) 0) ptr (src u))
    (wide : CubeDeck.minimumWidth F L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ w)
    (word : (sa).after.packed ≤ 2^w) (reportCap : ∀ u, (V.teamPairs R raw u).length ≤ params.report.vertices)
    (digits : argumentWidth L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ params.report.cubeWidth)
    (fixed : ∀ p, L.table p=table) :
    ∃ E : CubeTriple.Fiber raw.1.2 ≃ ((u : Fin (R+1)) → Evaluator.Returns (CubeTriple.installGroups table)
        ((pub) u) ((mac) u) ((regs) u) ((original) u)),
      ∀ f, let next := V.withPrivate R raw f
        let Y := fun u => V.signedInputs R next u header profile cells cables maxRows stride table params
        (∀ u, let out := E f u
          DiagonalResidueRAM.TraceOK out.val.1 (((enc f.val).2 u).val) out.val.1.length ∧
            traceCost out.val.1 ≤ (CubeDeck.install table).slots+V.ownedTicks R raw header profile cells cables maxRows stride pub u ∧
            CubePacket.Prepared (Y u) ((pub) u) out.val.2.2 ∧
            CubePacket.Sources (Y u) ((sa).tasks u.val (readings ((pub) u) 0) (offsets u) (control u)) ∧
            (∀ x : View L.dimension L.alphabet L.blocks (L.copies*L.bitWidth), group (x.row axis).1=u →
              (V.bankData R next packet single).Holds out.val.2.2 x) ∧
            (∃ mid : Memory w, CubeTriple.Readback
              (l:=(ar).scanner (readings ((pub) u) 0) u.val (axis).val (ar).rowSelectorBits)
              (V.bankData R next packet single) number (ar).powerBase (ar).vertexBase (ar).publicBase mid out.val.2.2 ∧
              ∀ a < fresh, mid a=(original) u a)) ∧
          (∏ u, ∏ i, (Y u).scalar i) = cubeTermWeight L.table (fun _ _ => 1) (V.read R next).2.2 := by
  let fr (u : Fin (R+1)) := (sa).lookupFrame (V.teamPairs R raw u).length
  let A := V.bankData R raw packet single
  have space (u : Fin (R+1)) : readings ((pub) u) 0+112 ≤ fresh ∧ CubeConstants.arenaEnd fresh (CubeDeck.entry table)<2^w := by
    have cap := (congrArg List.length (V.numbered_pairs R raw u)).symm ▸ CubeAllocation.team_count ar axis number u.val
    obtain ⟨lo,ds,_,_,rf,ids,top⟩ := (sa).lookup_rooms A rfl cap (reportCap u) digits (room u).primary word
    exact ⟨lo,ds.trans_lt (by omega)⟩
  have loadedFields u := writer.returned_constant_fields ar (readings ((pub) u) 0) count (tab u) (room u).primary
    (frame u) _ ptr u (fields u)
  have one (u : Fin (R+1)) : ∃ x : Evaluator.Returns (CubeDeck.install table) ((pub) u) ((mac) u) ((regs) u) ((original) u),
      DiagonalResidueRAM.TraceOK x.val.1 [] x.val.1.length ∧ traceCost x.val.1 ≤ (CubeDeck.install table).slots ∧
        CubeDeck.At table (fr u) fresh (readings x.val.2.2) ∧ ∀ a < fresh, x.val.2.2 a=(original) u a := by
    obtain ⟨es,z,mz,run,cost,deck,keep,clean⟩ := CubeDeck.install_run table (fr u) fresh ((pub) u) ((mac) u) ((regs) u)
      ((original) u) (space u).1 (space u).2 wide (loadedFields u)
    exact ⟨⟨(es,z,mz),run⟩,⟨rfl,List.flatMap_eq_nil_iff.mpr fun e he => (clean e he).1,fun e he => (clean e he).2⟩,cost,deck,keep⟩
  choose init ok cost deck kept using one
  let loaded (u : Fin (R+1)) := (init u).val.2.2
  let scan (u : Fin (R+1)) := (ar).scanner (readings ((pub) u) 0) u.val (axis).val (ar).rowSelectorBits
  let actual := (ar).header.header+13
  let claim := (ar).header.header+13+(ar).header.entries
  have setup (u : Fin (R+1)) : PhysicalSetup (l:=scan u) A number (ar).powerBase (ar).vertexBase (ar).publicBase actual claim
      (decl).2 ((pub) u) (loaded u) := by
    have fit := CubeDeck.fits table (fr u) fresh (readings ((pub) u) 0) (space u).1 (space u).2 wide
    obtain ⟨metadata,received⟩ := writer.replayInputs_after_install ar decl group symbols u (fr u) (CubeDeck.entry table) count
      banks spacing (room u) (tab u) (frame u) (scanner u) fit (loadedFields u) (init u).property
    exact (ar).replaySetup (V.owners R) Fin.valEmbedding raw.1 u ((pub) u) (loaded u) decl (delivery.receivedRows g group)
      rfl emits (room u) metadata received
  have primary (u : Fin (R+1)) (j : ℕ) (low : j<112) (other : j≠13) :
      readings (loaded u) (readings ((pub) u) 0+j)=src u (readings ((pub) u) 0+j) := by
    have a := (Nat.add_lt_add_left low (readings ((pub) u) 0)).trans_le (room u).primary
    have keep := congrArg Fin.val (kept u _ ((Nat.add_lt_add_left low (readings ((pub) u) 0)).trans_le (space u).1))
    exact keep.trans (writer.returned_static ar (readings ((pub) u) 0) count (tab u) u _
      (a.trans_le (Evaluator.secondary_le_records ar)) (by rw [frame u]; exact Nat.add_left_cancel.mt other))
  have originalFrame (u : Fin (R+1)) : Frame.resident {(fr u) with count:=readings (loaded u) (readings ((pub) u) 0+46)}
      (readings ((pub) u)) (readings (loaded u)) := by
    obtain ⟨ds,_,rf,wd,vt⟩ := pointers u
    obtain ⟨z,o,rec,_⟩ := fields u
    exact ⟨rfl,(primary u 78 (by decide) (by decide)).trans (scanner u).triples,(primary u 79 (by decide) (by decide)).trans rec,
      (primary u 80 (by decide) (by decide)).trans rf,(primary u 45 (by decide) (by decide)).trans ds,
      (primary u 81 (by decide) (by decide)).trans z,(primary u 82 (by decide) (by decide)).trans o,
      (primary u 83 (by decide) (by decide)).trans wd,(primary u 84 (by decide) (by decide)).trans vt⟩
  obtain ⟨E,cert⟩ := V.native_owned_dictionary R raw scan (fun _ => packet) (fun _ => single) (fun _ => (ar).powerBase)
    (fun _ => (ar).vertexBase) (fun _ => (ar).publicBase) (fun _ => actual) (fun _ => claim) (decl).2 pub mac
    (fun u => (init u).val.2.1) loaded setup
  let c := ownedGroups L.dimension L.bitWidth L.copies L.alternatives L.supply
  let J := Equiv.piCongrRight (fun u => CubeDeck.prepend table c (init u))
  refine ⟨E.trans J,fun f => ?_⟩
  let next := V.withPrivate R raw f
  obtain ⟨teams,product⟩ := cert f
  constructor
  · intro u
    obtain ⟨bits,charge,read,_⟩ := teams u
    have ready := V.signed_cube_of_readback R next u header profile cells cables maxRows stride table params ((pub) u)
      (loaded u) (E f u).val.2.2 (offsets u) (control u) read (deck u) (originalFrame u)
      ((primary u 47 (by decide) (by decide)).trans (fields u).2.2.2)
      ((primary u 71 (by decide) (by decide)).trans (pointers u).destination) (room u).primary word (reportCap u) digits
    change DiagonalResidueRAM.TraceOK ((init u).val.1++(E f u).val.1) _ ((init u).val.1++(E f u).val.1).length ∧
      traceCost ((init u).val.1++(E f u).val.1) ≤ _ ∧ _
    exact ⟨by simpa only [List.nil_append,List.length_append] using (ok u).append bits,
      (RAMBuckets.cost_append ..).trans_le (Nat.add_le_add (cost u) charge),ready.1,ready.2,
      fun x own => read.views x (congrArg Fin.val own),loaded u,read,kept u⟩
  · refine (Finset.prod_congr rfl fun u _ => ?_).trans product
    exact V.cubeInputs_product R next u packet _ rfl table fresh _ fixed

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalProducedRoster.lean
section

/-! # Occupied task rows on the physical signed sparse argument source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch CellPacket CellPacket.Supplement.Batch TypedTaskBuilder

variable {w n : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    {Site : Type}

/-- The occupied rows and disjoint memory intervals of a native task source.
All equalities specify physical data produced by the builder and sparse writer. -/
structure ProducedRoster (a : SignedTaskArena.Layout) (l : CellControlRows.Layout) (raw : ℕ → ℕ)
    (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record) (src : SparseCallInput pub m) : Prop where
  fields : l.toLayout.Fields raw
  room : l.toLayout.Room raw w
  span : ∀ c < l.cells, raw (l.sorted+l.padded+(l.stops+c))-raw (l.sorted+l.padded+c)-1=3*((p c).parts.length+3)
  frameLow : l.frame+16≤l.sorted ∧ l.frame+16≤l.merged
  callsHigh : l.sorted+l.padded≤l.calls ∧ l.merged+l.cells≤l.calls
  merge : src.merge=(fun i => (produced l raw p geom extra i).cell)
  count : src.count=l.before raw l.cells
  layout : src.layout=SparseExterior.batchLayout a l.frame l.control src.count
  globals : ∀ i < src.count, (src.owned i).global<a.fragments.cells
  widths : ∀ i < src.count, (src.owned i).field.bytes.length≤a.fragments.stride
  early : l.frame+112≤a.fragments.external
  /-- Physical starts of the compressed tasks' call, scratch and burst arrays. -/
  taskArena : l.toLayout.Arenas raw w src.tasks

/-- Every source obtained by the native supplemental and compressed-row constructor
has the roster it actually encoded. Compact ordinals are decoded in the original
global order by the task producer. -/
theorem SparseCallInput.ofOwned_roster (a : SignedTaskArena.Layout) (l : CellControlRows.Layout) (raw : ℕ → ℕ)
    (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record) (cells : ℕ → SparseExterior.Owned)
    {fp fields room image word hdr fourRoom table four callBase cellCount reportCount controller span frameLow callsHigh
      controlLo controlHi ctrlSorted ctrlMerged early mergeFields ranges global extent spans tails inputs intervals region arenas cap} :
    ProducedRoster a l raw p geom extra (SparseCallInput.ofOwned (n:=n) pub mac s m a l raw p geom extra cells fp fields
      room image word hdr fourRoom table four callBase cellCount reportCount controller span frameLow callsHigh controlLo
      controlHi ctrlSorted ctrlMerged early mergeFields ranges global extent spans tails inputs intervals region arenas cap) := by
  refine ⟨fields,room,span,⟨by omega,by omega⟩,callsHigh,rfl,rfl,rfl,?_,?_,early,arenas⟩
  · intro i hi
    have h := (global_spec l.toLayout raw hi).1
    change (cells (globalCell l.toLayout raw i)).global<a.cube.cells
    rw [global _ h (global_spec l.toLayout raw hi).2.1,←cellCount]
    exact h
  · intro i hi
    exact extent _ (global_spec l.toLayout raw hi).1 (global_spec l.toLayout raw hi).2.1

/-- The same compact global ordinals for a fully populated source array. -/
theorem SparseCallInput.ofProduced_roster (a : SignedTaskArena.Layout) (l : CellControlRows.Layout) (raw : ℕ → ℕ)
    (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record) (cells : ℕ → SparseExterior.Owned)
    {fp fields room image word hdr fourRoom table four callBase cellCount reportCount controller span frameLow callsHigh
      controlLo controlHi ctrlSorted ctrlMerged early mergeFields ranges global extent spans tails inputs intervals region arenas cap} :
    ProducedRoster a l raw p geom extra (SparseCallInput.ofProduced (n:=n) pub mac s m a l raw p geom extra cells fp fields
      room image word hdr fourRoom table four callBase cellCount reportCount controller span frameLow callsHigh controlLo
      controlHi ctrlSorted ctrlMerged early mergeFields ranges global extent spans tails inputs intervals region arenas cap) :=
  SparseCallInput.ofOwned_roster a l raw p geom extra cells

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalProducedArgumentCells.lean
section

/-! # Private cells at the actual sparse argument producer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch CompactMachine CellSparse CellPacket TypedTaskBuilder
open CellPacket.Supplement.Batch

variable {w n : ℕ} {Site : Type} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (a : SignedTaskArena.Layout) (l : CellControlRows.Layout) (raw : ℕ → ℕ)
    (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record) (cells : ℕ → SparseExterior.Owned)

set_option maxHeartbeats 1400000

/-- The native exterior writer keeps the frame count, team, call pointer and
every global owner word. This also holds before the last seven-word publication. -/
theorem SparseCallInput.compressed_roster (src : SparseCallInput pub m) (f : Frame) (owner : ℕ → ℕ)
    (old : OwnerTable pub (written m src.merge src.count) f owner)
    (registers : ∀ i < src.layout.count, ∀ k ∈ [0,14,15], (src.owned i).Outside src.layout i (src.layout.frame+k))
    (owners : ∀ i < src.layout.count, ∀ j < f.count, (src.owned i).Outside src.layout i (f.address j)) :
    OwnerTable pub src.compressed f owner := by
  let patched := written m src.merge src.count
  have keep (x : ℕ) (clear : ∀ i < src.layout.count, (src.owned i).Outside src.layout i x) :
      src.compressed x=patched x := by
    apply Fin.ext
    change readings src.compressed x=readings patched x
    rw [src.image]
    exact SparseExterior.written_preserve src.layout src.owned (readings patched) (i:=0) (Nat.zero_le _) x
      (fun i _ hi => clear i hi)
  exact old.kept (fun k hk => keep _ (src.root ▸ fun i hi => registers i hi k hk))
    (fun i hi => keep _ (fun j hj => owners j hj i hi))

/-- The burst slot at a compact ordinal contains the supplemented logical
cell at the native global owner row. Its suffix is the physical span and
report encoding selected by that row. -/
theorem produced_call_burst (j : ℕ) :
    let i := globalCell l.toLayout raw j
    let row := produced l raw p geom extra j
    let layout := SparseExterior.batchLayout a l.frame l.control (l.before raw l.cells)
    let input := SparseExterior.logicalCell (p i) (extra i) (cells i).field
    (((cells i).typed layout row.typed).cell.burst w) =
      CompactFrame.pack w (Packet.input input.directory input.privateWires (cells i).field.bytes) := by
  intro i row layout input
  exact congrArg (fun packet => CompactFrame.pack w
    (RationalHitting.StackLanguage.codeWord packet ++ (cells i).field.bytes))
    (SparseExterior.supplemented_packet (l.atCell raw p i) (extra i) (cellLayout l raw i) (geom i))

/-- The scheduled physical word allowance on the owner rows supplies the
burst hypothesis of the native argument producer for its complete table. -/
theorem produced_call_cap
    (cap : ∀ i < l.cells, l.owner raw i=l.team →
      let input := SparseExterior.logicalCell (p i) (extra i) (cells i).field
      (CompactFrame.pack w (Packet.input input.directory input.privateWires (cells i).field.bytes)).length ≤
        TeamScales.width n (1/2)) :
    let layout := SparseExterior.batchLayout a l.frame l.control (l.before raw l.cells)
    ∀ j < l.before raw l.cells, let i := globalCell l.toLayout raw j
      (((cells i).typed layout (produced l raw p geom extra j).typed).cell.burst w).length ≤ TeamScales.width n (1/2) := by
  intro layout j hj i
  have ordinal := global_spec l.toLayout raw hj
  exact (congrArg List.length (produced_call_burst (w := w) a l raw p geom extra cells j)).le.trans
    (cap i ordinal.1 ordinal.2.1)

/-- Read the global roster in any sparse memory returned with the producer's
actual occupied row names and layout. No identity of the input witness
constructed by a prior existential choice is needed. -/
theorem ProducedRoster.compressed {src : SparseCallInput pub m} (roster : ProducedRoster a l raw p geom extra src)
    (fp : (pub 0).val=l.frame) (image : readings m=l.toLayout.published raw)
    (calls : l.calls=a.before.limit) (cellsFit : l.cells≤a.cube.cells) :
    OwnerTable pub src.compressed ⟨l.team,l.calls,l.cells⟩ (l.owner raw) := by
  let f := Frame.mk l.team l.calls l.cells
  have old : OwnerTable pub (written m src.merge src.count) f (l.owner raw) := by
    rw [roster.merge,roster.count]
    exact ownerTable_supplemented l raw p geom extra fp roster.fields roster.room image roster.span roster.frameLow roster.callsHigh
  have protectedRows := SparseExterior.frame_owners_outside a l.frame l.control src.count src.owned f
    roster.globals roster.widths roster.early calls cellsFit
  exact src.compressed_roster pub m f _ old (by
    rw [roster.layout]
    intro i hi j member
    exact protectedRows.1 i hi j (by simp only [List.mem_cons,List.not_mem_nil,or_false] at member; omega))
    (by rw [roster.layout]; exact protectedRows.2)

/-- The actual compressed memory retains the entire global owner column. -/
theorem SparseCallInput.ofOwned_compressed
    {fp fields room image word hdr fourRoom table four callBase cellCount reportCount controller span frameLow callsHigh
      controlLo controlHi ctrlSorted ctrlMerged early mergeFields ranges global extent spans tails inputs intervals region arenas cap} :
    let src := SparseCallInput.ofOwned (n:=n) pub mac s m a l raw p geom extra cells fp fields room image
      word hdr fourRoom table four callBase cellCount reportCount controller span frameLow callsHigh controlLo controlHi
      ctrlSorted ctrlMerged early mergeFields ranges global extent spans tails inputs intervals region arenas cap
    OwnerTable pub src.compressed ⟨l.team,l.calls,l.cells⟩ (l.owner raw) := by
  let src := SparseCallInput.ofOwned (n:=n) pub mac s m a l raw p geom extra cells fp fields room image word hdr
    fourRoom table four callBase cellCount reportCount controller span frameLow callsHigh controlLo controlHi ctrlSorted
    ctrlMerged early mergeFields ranges global extent spans tails inputs intervals region arenas cap
  have kept : ProducedRoster a l raw p geom extra src := SparseCallInput.ofOwned_roster a l raw p geom extra cells
  exact kept.compressed pub m a l raw p geom extra fp image callBase cellCount.le

/-- The actual owned-row producer determines the typed source, physical
compressed operand, and its logical supplemented input at the same global
cell. Only owned rows require the private time bound. -/
noncomputable def SparseCallInput.ofOwnedCells
    {fp fields room image word hdr fourRoom table four callBase cellCount reportCount controller span frameLow callsHigh
      controlLo controlHi ctrlSorted ctrlMerged early mergeFields ranges global extent spans tails inputs intervals region arenas cap}
    (paid : ∀ i < l.cells, l.owner raw i=l.team →
      let c := SparseExterior.logicalCell (p i) (extra i) (cells i).field
      c.directory.ProfileWidths ∧ SparseExterior.clock w c.directory c.privateWires (cells i).field ≤ n^25) :
    SparseArgumentCells n (SparseCallInput.ofOwned (n:=n) pub mac s m a l raw p geom extra cells fp fields room image
      word hdr fourRoom table four callBase cellCount reportCount controller span frameLow callsHigh controlLo controlHi
      ctrlSorted ctrlMerged early mergeFields ranges global extent spans tails inputs intervals region arenas cap) := by
  let src := SparseCallInput.ofOwned (n:=n) pub mac s m a l raw p geom extra cells fp fields room image word hdr
    fourRoom table four callBase cellCount reportCount controller span frameLow callsHigh controlLo controlHi ctrlSorted
    ctrlMerged early mergeFields ranges global extent spans tails inputs intervals region arenas cap
  have roster : OwnerTable pub src.compressed ⟨l.team,l.calls,l.cells⟩ (l.owner raw) :=
    SparseCallInput.ofOwned_compressed pub mac s m a l raw p geom extra cells
  refine ⟨Site,p,extra,(fun i => (cells i).field),rfl,?_,?_,?_⟩
  · rw [roster.frame]
    exact (Nat.le_of_lt room.calls)
  · intro i _ _
    rfl
  · intro i hi mine
    change i < (Frame.ofMemory pub src.compressed).count at hi
    change readings src.compressed ((Frame.ofMemory pub src.compressed).address i)=(Frame.ofMemory pub src.compressed).team at mine
    rw [roster.frame] at hi mine
    exact paid i hi ((roster.atRow i hi).symm.trans mine)

/-- The same logical cells for a producer supplied with a full array of fields. -/
noncomputable def SparseCallInput.ofProducedCells
    {fp fields room image word hdr fourRoom table four callBase cellCount reportCount controller span frameLow callsHigh
      controlLo controlHi ctrlSorted ctrlMerged early mergeFields ranges global extent spans tails inputs intervals region arenas cap}
    (paid : ∀ i < l.cells, l.owner raw i=l.team →
      let c := SparseExterior.logicalCell (p i) (extra i) (cells i).field
      c.directory.ProfileWidths ∧ SparseExterior.clock w c.directory c.privateWires (cells i).field ≤ n^25) :
    SparseArgumentCells n (SparseCallInput.ofProduced (n:=n) pub mac s m a l raw p geom extra cells fp fields room image
      word hdr fourRoom table four callBase cellCount reportCount controller span frameLow callsHigh controlLo controlHi
      ctrlSorted ctrlMerged early mergeFields ranges global extent spans tails inputs intervals region arenas cap) :=
  SparseCallInput.ofOwnedCells pub mac s m a l raw p geom extra cells paid

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalProducedArgumentWindows.lean
section

/-! # The actual emitted task fits the physical signed argument windows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch CompactMachine CellSparse CellPacket TypedTaskBuilder
open CellPacket.Supplement.Batch

variable {w n : ℕ} {Site : Type} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (a : SignedTaskArena.Layout) (l : CellControlRows.Layout) (raw : ℕ → ℕ)
    (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record) (cells : ℕ → SparseExterior.Owned)

/-- The unpacked payload at the compact ordinal has the actual selected
private-cell directory, private width and physical compact exterior. -/
theorem produced_call_payload (j : ℕ) :
    let i := globalCell l.toLayout raw j
    let row := produced l raw p geom extra j
    let layout := SparseExterior.batchLayout a l.frame l.control (l.before raw l.cells)
    let input := SparseExterior.logicalCell (p i) (extra i) (cells i).field
    ((cells i).typed layout row.typed).cell.payload =
      Packet.input input.directory input.privateWires (cells i).field.bytes := by
  intro i row layout input
  exact congrArg (fun packet => RationalHitting.StackLanguage.codeWord packet ++ (cells i).field.bytes)
    (SparseExterior.supplemented_packet (l.atCell raw p i) (extra i) (cellLayout l raw i) (geom i))

/-- The physical compaction bound on each owned cell pays directly for the
unpacked scratch bytes and the burst words of each produced typed argument. -/
theorem produced_call_windows {n w : ℕ} (hn : 1≤n) (hw : 0<w) (hW : w≤n)
    (scratch : SignedTaskArena.scratchWindow n≤a.p.scratchStride)
    (burst : SignedTaskArena.burstWindow n≤a.p.burstStride)
    (cap : ∀ c < l.cells, l.owner raw c=l.team →
      let input := SparseExterior.logicalCell (p c) (extra c) (cells c).field
      (CompactFrame.pack w (Packet.input input.directory input.privateWires (cells c).field.bytes)).length ≤ TeamScales.width n (1/2)) :
    let layout := SparseExterior.batchLayout a l.frame l.control (l.before raw l.cells)
    ∀ j < l.before raw l.cells, let i := globalCell l.toLayout raw j
      let task := ((cells i).typed layout (produced l raw p geom extra j).typed).cell
      task.payload.length≤a.p.scratchStride ∧ (task.burst w).length≤a.p.burstStride := by
  intro layout j hj i task
  have index := global_spec l.toLayout raw hj
  have allowance := cap i index.1 index.2.1
  let input := SparseExterior.logicalCell (p i) (extra i) (cells i).field
  have rooms := SignedTaskArena.windows_of_packet input.directory (cells i).field hn hw hW allowance
  exact ⟨(congrArg List.length (produced_call_payload a l raw p geom extra cells j)).le.trans (rooms.2.1.trans scratch),
    (congrArg List.length (produced_call_burst (w:=w) a l raw p geom extra cells j)).le.trans (rooms.2.2.trans burst)⟩

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallySignedHeaderRoute.lean
section

/-! # The parsed signed claim at the genuine route and owned traversal return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator ProcessorSlots JointHeader SignedTaskArena
open private detOfUnsigned from OAI.Computability.BorderVNP.FiniteDiagonalCubeMeanPlan

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)} (sa : SignedTaskArena.Layout)
variable {decl : LengthDeclaration sa.cube.n sa.cube.header.d} {group : Fin sa.cube.header.d → Fin (R+1)}
variable {F : TeamRows.Returns (Fin (R+1)) sa.cube w}
variable {owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks → Selector sa.cube.n sa.cube.K sa.cube.h) →
  Fin sa.cube.header.d → Fin (R+1)} {template : Frame} {count : ℕ}

set_option maxRecDepth 9000 in
/-- The original parsed header lies below all packet banks. Every genuine route,
fixed table installation and owned traversal preserves each of its physical words
except the two published frame counts. -/
theorem SharedWriters.returned_header_word (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) sa.cube.header.blocks sa.cube.K sa.cube.h decl group)
    (handoff : OwnedHandoff f g src sa.cube decl group template sa.id count F)
    {q : NativeAssignments.Routed (b := sa.cube.b) (s := sa.cube.s) owners}
    (receipt : ObservedOwned sa.cube decl group F owners (f.receivedRows g group) q)
    (u : Fin (R+1)) (x : ℕ) (lo : x<sa.cube.header.header)
    (shared : x≠(F.pub u 0).val+13) (owned : x≠(F.pub u 0).val+46) :
    readings (F.output u) x=src u x := by
  have setup := writer.owned_setup symbols handoff receipt u
  let frame := CubeConstants.inArena template sa.cube.stop sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s
  let base := CubeConstants.idBase sa.cube.stop sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s
  obtain ⟨_,installed⟩ := handoff.install u
  have install := CubeConstants.install_run (H u).pub (H u).macros (H u).history.val.2.1 (H u).history.val.2.2
    frame base sa.id (handoff.fits u) (handoff.fields u)
  have image := ((install.asTest (detOfUnsigned _ (CubeConstants.install_unsigned sa.id).1)).sound installed).2
  have below : x<sa.cube.stop := by
    obtain ⟨_,_,_,publicBase,pair,cell⟩ := sa.cube.separated
    have primary := sa.cube.group_order.1
    omega
  have kept := ReaderKept.afterOwned_word sa.cube template sa.id image setup (F.path u) x ⟨by omega,below⟩ owned
  have old := writer.returned_static sa.cube (readings (H u).pub 0) count (handoff.table u) u x
    (lo.trans_le (Evaluator.secondary_le_records sa.cube)) (by rw [handoff.frame]; simpa only [handoff.pub,readings] using shared)
  exact (congrArg Fin.val kept).trans old

/-- On the positive branch the original arbitrary parsed claim, the descriptor
pointer and machine width all survive into the recovered owned return. -/
theorem SharedWriters.returned_header_seed {reserve axes groups cap width : ℕ}
    (A : StartupArena) (p : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width)
    (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) sa.cube.header.blocks sa.cube.K sa.cube.h decl group)
    (handoff : OwnedHandoff f g src sa.cube decl group template sa.id count F)
    {q : NativeAssignments.Routed (b := sa.cube.b) (s := sa.cube.s) owners}
    (receipt : ObservedOwned sa.cube decl group F owners (f.receivedRows g group) q)
    (u : Fin (R+1)) (prior : Memory w) (frame : (F.pub u 0).val=A.frame)
    (size : A.header=PositiveFields.width reserve axes groups cap sa.cube.teams sa.dim width)
    (position : A.next ≤ sa.cube.header.header) :
    let raw := rawAddress A reserve axes groups cap
    HeaderSeed sa p (F.pub u) raw u.val prior →
    (∀ x,headerSeedRead A.frame raw (sa.cube.teams*sa.dim*width) x → src u x=readings prior x) →
    HeaderSeed sa p (F.pub u) raw u.val (F.output u) := by
  intro raw seed before
  apply seed.transfer
  intro x hx
  rw [frame] at hx
  obtain ⟨lower,_,endPins⟩ := rawAddress_room sa A size
  have under := (seedRead_before_pins sa A size hx).trans_le (endPins.trans position)
  exact Fin.ext ((writer.returned_header_word sa symbols handoff receipt u x under
    (frame ▸ headerSeedRead_other hx lower (j:=13) (by decide) (by decide))
    (frame ▸ headerSeedRead_other hx lower (j:=46) (by decide) (by decide))).trans (before x hx))

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallySignedHeaderWriters.lean
section

/-! # The original signed header on the shared writer’s physical input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM Packing TeamContraction TeamContraction.JointHeader TeamContraction.ProcessorSlots
open BorderVNP.Cube BorderVNP.Cube.Physical RoutingISA.Evaluator RoutingISA.Transmission

variable {w reserve axes groups cap width : ℕ} (l : Layout) (A : StartupArena)
variable (p : PositiveFields reserve axes groups cap l.cube.teams l.dim width)
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} (team : ℕ) (frame : (pub 0).val=A.frame)
variable (size : A.header=PositiveFields.width reserve axes groups cap l.cube.teams l.dim width)
local_atom "raw" => rawAddress A reserve axes groups cap
local_atom "seed" => HeaderSeed l p pub raw team

include frame size in
/-- Reconstruction, private slot placement, and the actual demand-directory
publication preserve the previously copied claim in the post-pin image. -/
theorem HeaderSeed.afterEpochs {o : ℕ} {s t : Bank w} {pinMem : Memory w} {fresh dest clock : ℕ}
    {out : Fin o → ℕ} {es geom slotted}
    (input : seed pinMem)
    (geometry : PackedHistoryCircuit.GeometryReturn pub mac s pinMem fresh dest clock out es t geom)
    (placement : PrivatePlacement.Layout) (image : placement.Image (readings geom) placement.entries (readings slotted))
    (base : ℕ) (rows : List Packing.Directory.Row)
    (low : A.next ≤ fresh ∧ A.next ≤ placement.raw ∧ A.next ≤ placement.scratch ∧ A.next ≤ base) :
    seed (Packing.Directory.ISA.publish slotted (pub 0).val base rows) := by
  apply input.transfer
  intro x hx
  rw [frame] at hx
  obtain ⟨lower,_,next⟩ := rawAddress_room l A size
  exact ReaderKept.afterEpochs_word geometry placement image base rows A.next x low
    ((seedRead_before_pins l A size hx).trans_le next) (frame ▸ headerSeedRead_other hx lower (j:=9) (by decide) (by decide))

include frame size in
/-- From the actual public schedule return, the genuine shared-row writer’s input
contains the same parsed fields and reference operands as the original geometry. -/
theorem HeaderSeed.sharedInput {R : ℕ} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)}
    {decl : LengthDeclaration l.cube.n l.cube.header.d} {group : Fin l.cube.header.d → Fin (R+1)} {pins : Pins.Layout}
    {s t : Bank w} {mem mt : Memory w} {es}
    (H : WriterHistory l.cube.n (Tally.selectorWidth l.cube.n l.cube.K l.cube.h) pub mac s mem es t mt)
    (cert : ReturnedWriters l.cube D pp lp owner decl group pins H) (input : seed mem)
    (placed : A.next ≤ l.cube.header.header) : seed H.sharedInput := by
  apply input.transfer
  intro x hx
  rw [frame] at hx
  obtain ⟨lower,_,next⟩ := rawAddress_room l A size
  have primary := (seedRead_before_pins l A size hx).trans_le (next.trans placed)
  have ne : x≠(pub 0).val+13 := frame ▸ headerSeedRead_other hx lower (j:=13) (by decide) (by decide)
  have data : x<(DataWriter.layout (readings pub) (readings H.dataInput)).output :=
    cert.emission.demand.records ▸ primary.trans_le (secondary_le_records l.cube)
  rw [H.dataImage cert.emission.demand.ready,DataWriter.publish,Function.update_of_ne ne,
    Directory.ISA.putWords_outside _ _ _ _ (.inl data)]
  exact cert.low x primary

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FragmentTaskDirectoryRoom.lean
section

/-! # Typed task-builder windows at the actual returned stable bucket memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM SignedTaskArena TypedTaskBuilder DiagonalTallyAllocation
open private before_order from OAI.Computability.BorderVNP.DiagonalReturnedClaimClock

variable {w u v k team frame offsets ctl : ℕ} {a : SignedTaskArena.Layout} {f : Layout} {m : Memory w}
    {fit : f.Fits w (readings m)} {cells : a.fragments.cells=f.cells} (e : SparseEmission a f m fit cells)
local_atom "old" => readings m
local_atom "nowMem" => readings e.output
local_atom "task" => a.tasks team frame offsets ctl

/-- Physical marker and supply bounds before native fragment emission. The
signed allocation locates the descriptor inverse rows below the receiving bank
and the report-tail counts above the fragment arena. -/
structure TaskSourceGeometry (a : SignedTaskArena.Layout) (frame offsets ctl : ℕ) (mem : ℕ → ℕ)
    (team : Option ℕ := none) : Prop where
  banks : frame+112 ≤ a.cube.hostDirectory
  offsetsLow : frame+112 ≤ offsets
  offsetsEnd : offsets+2*a.cube.cables+a.cube.cells ≤ ctl
  inverseEnd : a.p.sorted+2*a.p.padded ≤ a.cube.cellBank
  inverseControl : ctl+37 ≤ a.p.sorted ∨ a.p.sorted+2*a.p.padded ≤ ctl
  markers : a.cube.cells ≤ a.p.stops ∧ a.p.stops+a.cube.cells ≤ a.p.padded
  ranks : ∀ c < a.cube.cells, mem (a.p.sorted+a.p.padded+c)<a.p.padded ∧
    mem (a.p.sorted+a.p.padded+(a.p.stops+c))<a.p.padded
  /-- The sparse emitter overwrites one low word at `ctl+29`. A
  team-specific bound is valid whenever its physical owner table survives
  that write. A uniform bound works for any placement of the controller. -/
  extents :
    let fits := fun c => mem (offsets+2*a.cube.cables+c)+mem (a.before.tailWidths+c) ≤ a.cube.cellStride
    let allFit := ∀ c<a.cube.cells, fits c
    match team with
    | none => allFit
    | some u => allFit ∨
        ((∀ c<a.cube.cells, a.cube.hostDirectory+2*c ≠ ctl+29) ∧
          ∀ c<a.cube.cells, mem (a.cube.hostDirectory+2*c)=u → fits c)

/-- A source with a bound on every cell also bounds each team's owned cells. -/
theorem TaskSourceGeometry.atTeam {mem : ℕ → ℕ} (g : TaskSourceGeometry a frame offsets ctl mem) (t : ℕ) :
    TaskSourceGeometry a frame offsets ctl mem (some t) :=
  ⟨g.banks,g.offsetsLow,g.offsetsEnd,g.inverseEnd,g.inverseControl,g.markers,g.ranks,Or.inl g.extents⟩

/-- A true marker/supply geometry and the signed arena's single address ceiling
give every field of the native task-builder room certificate on the actual
returned bucket memory. -/
theorem SparseEmission.task_room_owned (control : f.control=ctl) (place : a.SparsePlacement frame ctl)
    (g : TaskSourceGeometry a frame offsets ctl old (some team)) (high : a.endAddress w u v k < 2^w) :
    (task).Room nowMem w := by
  have before := place.beforeControl
  have banks := place.beforeBank
  have host := a.open_table_order.2.1
  have cellsCap : a.cube.cells ≤ a.before.bound.cells := place.cells
  have first := place.primary
  have offLo := g.offsetsLow
  have offEnd := g.offsetsEnd
  have invEnd := g.inverseEnd
  obtain ⟨lowStop,stopFrag,_,_,_,_⟩ := a.sparse_order place.cells
  have frags : a.fragments.start ≤ a.fragments.limit := by rw [a.fragments.footprint]; omega
  have tailBase : a.before.tailWidths=a.fragments.limit := rfl
  have tailStop : a.before.tailWidths+a.cube.cells ≤ a.before.limit := by
    obtain ⟨_,_,_,_,_,_,_,_⟩ := before_order a.before
    change a.before.start+a.cube.cells ≤ a.before.limit
    have first : a.before.start+a.before.bound.cells=a.before.supplement := rfl
    omega
  have low (a₀ : ℕ) (ne : a₀≠ctl+29) (hi : a₀<a.cube.cellBank) : (nowMem) a₀ = old a₀ :=
    e.original _ (control ▸ ne) (.inl (hi.trans_le (lowStop.trans stopFrag)))
  have rank (c : ℕ) (hc : c<a.cube.cells) : (nowMem) (a.p.sorted+a.p.padded+c)<a.p.padded ∧
      (nowMem) (a.p.sorted+a.p.padded+(a.p.stops+c))<a.p.padded := by
    have mk := g.markers
    have separate := g.inverseControl
    rw [low _ (by omega) (by omega),low _ (by omega) (by omega)]
    exact g.ranks c hc
  have ext (c : ℕ) (hc : c<a.cube.cells) (belongs : (task).owner nowMem c=team) :
      (nowMem) (offsets+2*a.cube.cables+c)+(nowMem) (a.before.tailWidths+c) ≤ a.before.limit := by
    rw [low _ (by omega) (by omega),e.original _ (by rw [control]; omega) (.inr (by omega))]
    have size : old (offsets+2*a.cube.cables+c)+old (a.before.tailWidths+c) ≤ a.cube.cellStride := by
      obtain allFit | ⟨separate,ownedFit⟩ := g.extents
      · exact allFit c hc
      · apply ownedFit c hc
        change (nowMem) (a.cube.hostDirectory+2*c)=team at belongs
        rw [low _ (separate c hc) (by omega)] at belongs
        exact belongs
    have single := Nat.mul_le_mul_right a.cube.cellStride (show 1 ≤ a.cube.cells by omega)
    rw [Nat.one_mul] at single
    change a.cube.cellBank+a.cube.cells*a.cube.cellStride ≤ a.fragments.start at stopFrag
    omega
  have inputs : (task).InputBounds nowMem a.before.limit := by
    refine ⟨?_,?_,?_,g.markers,rank,ext⟩
    · change frame+112 ≤ _ ∧ ctl+28 ≤ _; omega
    · change a.cube.hostDirectory+2*a.cube.cells ≤ _ ∧ offsets+2*a.cube.cables+a.cube.cells ≤ _ ∧
        a.before.tailWidths+a.cube.cells ≤ _ ∧ a.p.sorted+2*a.p.padded ≤ _
      omega
    · change frame+112 ≤ a.cube.hostDirectory ∧ frame+112 ≤ offsets ∧ frame+112 ≤ a.before.tailWidths ∧ frame+112 ≤ a.p.sorted
      have := g.banks; omega
  have endFit : a.after.start < 2^w := by
    have last : a.after.start ≤ a.after.localBase := by rw [AfterTasks.localBase,a.after.footprint]; omega
    dsimp only [SignedTaskArena.Layout.endAddress,SignedTaskArena.Layout.entry,DiagonalResidueRAM.gateBase,
      SignedTaskArena.Layout.valuation,SignedTaskArena.Layout.tallyBits] at high
    omega
  exact windows_room task nowMem a.before.limit a.p.scratchStride a.p.burstStride w inputs endFit

/-- The original fully bounded source can likewise be used at any team. -/
theorem SparseEmission.task_room (control : f.control=ctl) (place : a.SparsePlacement frame ctl)
    (g : TaskSourceGeometry a frame offsets ctl old) (high : a.endAddress w u v k < 2^w) :
    (task).Room nowMem w :=
  e.task_room_owned control place (g.atTeam team) high

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FragmentTaskDirectoryReturn.lean
section

/-! # Typed input fields and numerical room on each native stable-bucket return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM FragmentRows

variable {w u v k ctl team offsets live ports : ℕ} (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (a : SignedTaskArena.Layout)
local_atom "head" => readings pub 0
local_atom "mem" => readings m
local_atom "f" => FragmentRows.Layout.fromFrame head mem
local_atom "task" => a.tasks team head offsets ctl

/-- Every native return of the joined fragment emitter and bucket has the
exact field loads and numeric room used by the next task builder. The two
predicates refer to the actual output memory of that particular return. -/
theorem task_inputs_of_return_owned (fit : (f).Fits w mem) (ptr : mem (head+92)=ctl)
    (words : ∀ i : Fin 37, mem (ctl+i.val)=a.controls i.val)
    (place : a.SparsePlacement head ctl) (cables : (f).host.count = a.cube.cables)
    (raw : mem (head+9) ≤ a.cube.maxRows) (cellCount : mem (head+11)=a.cube.cells)
    (high : a.endAddress w u v k < 2^w)
    (outer : (a.controlRows team head offsets ctl live ports).Fields mem)
    (calls : mem (head+14)=a.before.limit) (tasks : mem (head+89)=(task).tasks)
    (geometry : TaskSourceGeometry a head offsets ctl mem (some team))
    (x : Returns (.seq FragmentRows.program FragmentBucket.program) pub mac s m) :
    (task).Fields (readings x.val.2.2) ∧ (task).Room (readings x.val.2.2) w := by
  have order := a.sparse_order place.cells
  have below : ctl+37 ≤ a.fragments.quads := place.beforeBank.trans (order.1.trans order.2.1)
  obtain ⟨e,_,out⟩ := emission_of_return pub mac s m a fit ptr words place.beforeControl below
    cables raw cellCount high x.property
  rw [←out]
  exact ⟨e.task_fields ptr place outer calls tasks words,e.task_room_owned ptr place geometry high⟩

/-- A source bounded at every cell supplies the same native task-builder input. -/
theorem task_inputs_of_return (fit : (f).Fits w mem) (ptr : mem (head+92)=ctl)
    (words : ∀ i : Fin 37, mem (ctl+i.val)=a.controls i.val)
    (place : a.SparsePlacement head ctl) (cables : (f).host.count = a.cube.cables)
    (raw : mem (head+9) ≤ a.cube.maxRows) (cellCount : mem (head+11)=a.cube.cells)
    (high : a.endAddress w u v k < 2^w)
    (outer : (a.controlRows team head offsets ctl live ports).Fields mem)
    (calls : mem (head+14)=a.before.limit) (tasks : mem (head+89)=(task).tasks)
    (geometry : TaskSourceGeometry a head offsets ctl mem)
    (x : Returns (.seq FragmentRows.program FragmentBucket.program) pub mac s m) :
    (task).Fields (readings x.val.2.2) ∧ (task).Room (readings x.val.2.2) w :=
  task_inputs_of_return_owned pub mac s m a fit ptr words place cables raw cellCount high outer calls tasks (geometry.atTeam team) x

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FragmentArgumentInputArena.lean
section

/-! # Real public argument inputs on the signed fragment and task arenas -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM ScheduleClock FragmentRows

variable {w u v k ctl team offsets live ports : ℕ} (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (a : SignedTaskArena.Layout)
local_atom "head" => readings pub 0
local_atom "mem" => readings m
local_atom "f" => FragmentRows.Layout.fromFrame head mem
local_atom "task" => a.tasks team head offsets ctl

/-- Place the emitter, stable bucket and task builder in the actual signed
argument stage. The final sparse continuation is queried at its own builder's
published image for each returning bucket memory. -/
noncomputable def ArgumentInput.ofOwnedArena (fit : (f).Fits w mem) (ptr : mem (head+92)=ctl)
    (words : ∀ i : Fin 37, mem (ctl+i.val)=a.controls i.val)
    (place : a.SparsePlacement head ctl) (cables : (f).host.count=a.cube.cables)
    (raw : mem (head+9) ≤ a.cube.maxRows) (cellCount : mem (head+11)=a.cube.cells)
    (high : a.endAddress w u v k < 2^w)
    (outer : (a.controlRows team head offsets ctl live ports).Fields mem)
    (calls : mem (head+14)=a.before.limit) (tasks : mem (head+89)=(task).tasks)
    (geometry : TaskSourceGeometry a head offsets ctl mem (some team))
    (continuation : ∀ x : Returns (.seq FragmentRows.program FragmentBucket.program) pub mac s m,
      ∀ result : Memory w, readings result=(task).published (readings x.val.2.2) → SparseCallInput pub result) :
    ArgumentInput pub mac s m := by
  have order := a.sparse_order place.cells
  have below : ctl+37 ≤ a.fragments.quads := place.beforeBank.trans (order.1.trans order.2.1)
  have src := task_inputs_of_return_owned pub mac s m a fit ptr words place cables raw cellCount high outer calls tasks geometry
  exact ⟨FragmentDirectoryInput.ofArena pub m a fit ptr words place.beforeControl below cables raw cellCount high,
    task,rfl,fun x => (src x).1,fun x => (src x).2,continuation⟩

/-- Construct the public argument input when every cell extent is already fitted. -/
noncomputable def ArgumentInput.ofArena (fit : (f).Fits w mem) (ptr : mem (head+92)=ctl)
    (words : ∀ i : Fin 37, mem (ctl+i.val)=a.controls i.val)
    (place : a.SparsePlacement head ctl) (cables : (f).host.count=a.cube.cables)
    (raw : mem (head+9) ≤ a.cube.maxRows) (cellCount : mem (head+11)=a.cube.cells)
    (high : a.endAddress w u v k < 2^w)
    (outer : (a.controlRows team head offsets ctl live ports).Fields mem)
    (calls : mem (head+14)=a.before.limit) (tasks : mem (head+89)=(task).tasks)
    (geometry : TaskSourceGeometry a head offsets ctl mem)
    (continuation : ∀ x : Returns (.seq FragmentRows.program FragmentBucket.program) pub mac s m,
      ∀ result : Memory w, readings result=(task).published (readings x.val.2.2) → SparseCallInput pub result) :
    ArgumentInput pub mac s m :=
  ArgumentInput.ofOwnedArena pub mac s m a fit ptr words place cables raw cellCount high outer calls tasks
    (geometry.atTeam team) continuation

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalArgumentFromReachedTask.lean
section

/-! # Preparing an argument input from its reached task-builder memory

The first two deterministic native producers can run before any sparse call
has returned. A sparse input on their one reached memory suffices on every
published image in the report continuation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM ScheduleClock FragmentRows

variable {w u v k ctl team offsets live ports : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (a : SignedTaskArena.Layout)

local_atom "head" => readings pub 0
local_atom "mem" => readings m
local_atom "f" => FragmentRows.Layout.fromFrame head mem
local_atom "task" => a.tasks team head offsets ctl

/-- Run the emitter, stable bucket and typed task builder on the post-report
memory, then use the sparse source at their actual return. Observing a full
argument return is unnecessary for constructing the inverse report fiber. -/
theorem ArgumentInput.ofOwnedTask (fit : (f).Fits w mem) (ptr : mem (head+92)=ctl)
    (words : ∀ i : Fin 37, mem (ctl+i.val)=a.controls i.val)
    (place : a.SparsePlacement head ctl) (cables : (f).host.count=a.cube.cables)
    (raw : mem (head+9)≤a.cube.maxRows) (cellCount : mem (head+11)=a.cube.cells)
    (high : a.endAddress w u v k<2^w)
    (outer : (a.controlRows team head offsets ctl live ports).Fields mem)
    (calls : mem (head+14)=a.before.limit) (tasks : mem (head+89)=(task).tasks)
    (geometry : TaskSourceGeometry a head offsets ctl mem (some team))
    (sparse : ∀ (first : Returns emitBucket pub mac s m) (e : SparseEmission a f m fit cellCount.symm),
      e.bank=first.val.2.1 → e.output=first.val.2.2 →
      ∀ next : Returns TypedTaskBuilder.program pub mac e.bank e.output,
        readings next.val.2.2=(task).published (readings e.output) → Nonempty (SparseCallInput pub next.val.2.2)) :
    Nonempty (ArgumentInput pub mac s m) := by
  have order := a.sparse_order place.cells
  have below := place.beforeBank.trans (order.1.trans order.2.1)
  let fr := FragmentDirectoryInput.ofArena pub m a fit ptr words place.beforeControl below cables raw cellCount high
  obtain ⟨events,bank,bucket,run,_,_⟩ := fragmentDirectory_run pub mac s m fr.layout fr.bucket fr.control fr.loaded fr.fit
    fr.base fr.rows fr.cells fr.room fr.header fr.frame fr.controlRoom
  let first : Returns emitBucket pub mac s m := ⟨(events,bank,bucket),run⟩
  obtain ⟨e,hb,hm⟩ := emission_of_return pub mac s m a fit ptr words place.beforeControl below cables raw cellCount high run
  have fields := e.task_fields ptr place outer calls tasks words
  have room := e.task_room_owned (team:=team) ptr place geometry high
  obtain ⟨trace,r,mt,rb,_,image⟩ := TypedTaskBuilder.program_run pub mac e.bank e.output task rfl fields room
  let next : Returns TypedTaskBuilder.program pub mac e.bank e.output := ⟨(trace,r,mt),rb⟩
  obtain ⟨arg⟩ := sparse first e hb hm next image
  refine ⟨ArgumentInput.ofOwnedArena pub mac s m a fit ptr words place cables raw cellCount high outer calls tasks geometry ?_⟩
  intro x result published
  have settled := (x.property.unique_of_deterministic (by decide) run).2.2
  have eqReads : readings result=readings mt :=
    published.trans ((congrArg (fun z : Memory w => (task).published (readings z)) (settled.trans hm.symm)).trans image.symm)
  have eqMemory : mt=result := funext fun z => Fin.ext (congrFun eqReads z).symm
  exact eqMemory ▸ arg

/-- Specialize the reached-task construction when all global extents are fitted. -/
theorem ArgumentInput.ofReachedTask (fit : (f).Fits w mem) (ptr : mem (head+92)=ctl)
    (words : ∀ i : Fin 37, mem (ctl+i.val)=a.controls i.val)
    (place : a.SparsePlacement head ctl) (cables : (f).host.count=a.cube.cables)
    (raw : mem (head+9)≤a.cube.maxRows) (cellCount : mem (head+11)=a.cube.cells)
    (high : a.endAddress w u v k<2^w)
    (outer : (a.controlRows team head offsets ctl live ports).Fields mem)
    (calls : mem (head+14)=a.before.limit) (tasks : mem (head+89)=(task).tasks)
    (geometry : TaskSourceGeometry a head offsets ctl mem)
    (sparse : ∀ (first : Returns emitBucket pub mac s m) (e : SparseEmission a f m fit cellCount.symm),
      e.bank=first.val.2.1 → e.output=first.val.2.2 →
      ∀ next : Returns TypedTaskBuilder.program pub mac e.bank e.output,
        readings next.val.2.2=(task).published (readings e.output) → Nonempty (SparseCallInput pub next.val.2.2)) :
    Nonempty (ArgumentInput pub mac s m) := by
  exact ArgumentInput.ofOwnedTask pub mac s m a fit ptr words place cables raw cellCount high outer calls tasks
    (geometry.atTeam team) sparse

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FragmentTaskGeometryPublication.lean
section

/-! # Address and marker bounds from the signed geometry output reservation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Packing Packing.RoutingOutputs GeometryAdvice

/-- The signed geometry emits its complete descriptor inverse after the
37 scalar controls and before the cube header. Its published marker and report
width bounds therefore suffice for the source geometry of the actual task scan. -/
theorem task_geometry_of_publication_at (a : SignedTaskArena.Layout) (mem : ℕ → ℕ) (scope : Option ℕ)
    {frame fresh profile gates outputs bits w J A descriptorColumn : ℕ}
    (low : frame+112 ≤ fresh) (cellCap : a.cube.cells ≤ a.p.report.cells)
    (total : a.cube.cables*3+(RoutingOutputs.count a.cube.cables a.cube.cells J A+
      ((a.cube.cells+(J+a.cube.cells))+(37+(descriptorColumn+2*a.p.padded)))) ≤ outputs)
    (cube : a.cube.header.header=Allocation.stop fresh profile gates outputs bits w) :
    let origin := Allocation.dest fresh profile gates outputs bits
    let tbl := bases origin a.cube.cables a.cube.cells J
    let ctl := controlsBase origin a.cube.cables a.cube.cells J A
    a.p.sorted=ctl+37+descriptorColumn →
    a.cube.cells ≤ a.p.stops ∧ a.p.stops+a.cube.cells ≤ a.p.padded →
    (∀ c < a.cube.cells, mem (a.p.sorted+a.p.padded+c)<a.p.padded ∧
      mem (a.p.sorted+a.p.padded+(a.p.stops+c))<a.p.padded) →
    (∀ c < a.cube.cells, scope.elim True (fun team => mem (a.cube.hostDirectory+2*c)=team) →
      mem (tbl.ends+2*a.cube.cables+c)+mem (a.before.tailWidths+c) ≤ a.cube.cellStride) →
    a.SparsePlacement frame ctl ∧ TaskSourceGeometry a frame tbl.ends ctl mem scope := by
  intro origin tbl ctl sorted markers ranks widths
  have start : frame+112 ≤ origin := by dsimp [origin,Allocation.dest,Allocation.temp]; omega
  have stop : origin+outputs ≤ a.cube.header.header := by
    rw [cube]; dsimp only [Allocation.stop,Allocation.packed,Allocation.dense,origin]; omega
  have address : frame+112 ≤ tbl.ends ∧ tbl.ends+2*a.cube.cables+a.cube.cells ≤ ctl ∧
      ctl+37+descriptorColumn+2*a.p.padded ≤ origin+outputs := by
    dsimp only [tbl,ctl,controlsBase,bases,RoutingOutputs.count] at total ⊢
    omega
  have headerBank := a.open_table_order.1
  obtain ⟨hdr,_,_,_,_,_,power,powers,group,team,owners,pairs,_⟩ := a.cube.group_order
  constructor
  · exact ⟨by omega,by omega,.inl (by omega),by omega,by omega,cellCap⟩
  · refine ⟨by omega,address.1,address.2.1,by omega,.inl (by omega),markers,ranks,?_⟩
    cases scope with
    | none => exact fun c hc => widths c hc trivial
    | some t => exact Or.inr ⟨fun c _ => by omega,fun c hc owned => widths c hc owned⟩

/-- An all-cell extent bound gives the unrestricted version of the same
physical marker and report geometry. -/
theorem task_geometry_of_publication (a : SignedTaskArena.Layout) (mem : ℕ → ℕ)
    {frame fresh profile gates outputs bits w J A descriptorColumn : ℕ}
    (low : frame+112 ≤ fresh) (cellCap : a.cube.cells ≤ a.p.report.cells)
    (total : a.cube.cables*3+(RoutingOutputs.count a.cube.cables a.cube.cells J A+
      ((a.cube.cells+(J+a.cube.cells))+(37+(descriptorColumn+2*a.p.padded)))) ≤ outputs)
    (cube : a.cube.header.header=Allocation.stop fresh profile gates outputs bits w) :
    let origin := Allocation.dest fresh profile gates outputs bits
    let tbl := bases origin a.cube.cables a.cube.cells J
    let ctl := controlsBase origin a.cube.cables a.cube.cells J A
    a.p.sorted=ctl+37+descriptorColumn →
    a.cube.cells ≤ a.p.stops ∧ a.p.stops+a.cube.cells ≤ a.p.padded →
    (∀ c < a.cube.cells, mem (a.p.sorted+a.p.padded+c)<a.p.padded ∧
      mem (a.p.sorted+a.p.padded+(a.p.stops+c))<a.p.padded) →
    (∀ c < a.cube.cells, mem (tbl.ends+2*a.cube.cables+c)+mem (a.before.tailWidths+c) ≤ a.cube.cellStride) →
    a.SparsePlacement frame ctl ∧ TaskSourceGeometry a frame tbl.ends ctl mem := by
  intro origin tbl ctl sorted markers ranks widths
  exact task_geometry_of_publication_at a mem none low cellCap total cube sorted markers ranks (fun c hc _ => widths c hc)

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyGadgetOperands.lean
section

/-! # The actual signed lookup deck produces the complete native tally operand list -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks DiagonalTallyPacketEmit
open VPVNP.BurstRAM FiniteEvaluator DiagonalTallyAllocation DiagonalTallyCellReports DiagonalTallyRAM

variable {w : ℕ} (a : Layout) (pub : Arg → Word w) (owner : Fin a.cube.header.d → ℕ) (team demand : ℕ)
variable (A : Data a.cube.n a.cube.header.d a.cube.header.blocks a.cube.b a.cube.h a.cube.K a.cube.s)

local_atom "lookup" => gadgetLookup a pub owner team demand A

/-- Compose the actual post-private-call raw gadget deck with the verified cell
operand scan. Only the additional cell count, descriptor base and parameter width
are read from the suffix controls. All packet triples, bits and IDs are already
certified by the owned-group receipt. -/
theorem gadgetOperands {banks : CellBanks.Layout} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    (alloc : ReportAllocation a.before a.after banks l cs q)
    (bankStart : banks.bankStart=a.cube.cellBank) (bankCount : banks.cells=a.cube.cells)
    (bankStride : banks.stride=a.cube.cellStride) (zeroAddr : l.zeroAddr=a.cube.stop)
    (frame : (pub 0).val=l.frame) (mac : TeamOpcode.Macros w 8) (s : Bank w) (mem : Memory w)
    (prepared : CubePacket.WordPrepared lookup a.id pub mem)
    (report : DiagonalTallyMaterialize.supplied mem (cellEnd cs q) q.descriptors (cellOperands cs q))
    (count : (mem (l.frame+35)).val=(cellOperands cs q).length)
    (table : (mem (l.frame+44)).val=a.after.descriptors) (params : (mem (l.frame+95)).val=l.parameters)
    (vertices : (lookup).frame.count ≤ a.p.report.vertices)
    (digits : argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s ≤ a.p.report.cubeWidth)
    (frameRoom : l.frame+101<a.after.start) (room : a.after.fresh<2^w)
    (idCap : ∀ i, a.id (((lookup).visits i).entry demand)<l.gadgets)
    (dim : l.parameters+l.gadgets ≤ 2^w) :
    let X := lookup
    let cells := cellOperands cs q
    let suffix := a.after.suffixFrame cells.length X.frame.count l.zeroAddr l.parameters
    let os := cells++suffix.packetOperands l.frame (a.cube.stop+1) (fun i => a.id ((X.visits i).entry demand))
    ∃ es t mt, Runs pub mac (.seq producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands) s mem es t mt ∧
      traceCost es ≤ selectedOperandsTicks X.frame.count X.frame.width ∧
      (∀ e∈es,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      DiagonalTallyMaterialize.supplied mt a.after.fresh a.after.descriptors os ∧
      (mt (l.frame+35)).val=os.length ∧ os.length ≤ a.after.bound.operands ∧
      (∀ k,operandReads a.after.descriptors os k → outsidePointers l.frame k ∧ k≠l.frame+34) ∧
      ∀ k,k<a.after.start → k≠l.frame+35 → mt k=mem k := by
  intro X cells suffix os
  have lits := a.literal_bounds
  have lower : banks.bankStart+banks.cells*banks.stride ≤ l.zeroAddr := by
    rw [bankStart,bankCount,bankStride,zeroAddr,lits.1]
  have oneLo : banks.bankStart ≤ a.cube.stop+1 := by rw [bankStart]; have := lits.1; omega
  have frameFields := prepared.frame
  change X.frame.resident (readings pub) (readings mem) at frameFields
  obtain ⟨ct,_,_,_,_,z,_,_,_⟩ := frameFields
  simp only [readings,frame] at ct z
  have addr : (mem (l.frame+47)).val=X.table := frame ▸ prepared.tableWord
  have dest : (mem (l.frame+71)).val=a.after.ids := frame ▸ prepared.dstWord
  have before (i : Fin X.frame.count) (r : Reference) (hr : r∈recipe (X.visits i).selector (X.visits i).vertex a.cube.b a.cube.s) :
      r.address (X.visits i).base l.zeroAddr (a.cube.stop+1)<a.after.start := by
    rw [zeroAddr]
    exact prepared.below i r hr
  have capacity (i : Fin X.frame.count) : l.parameters+a.id ((X.visits i).entry demand)<2^w :=
    (Nat.add_lt_add_left (idCap i) _).trans_le dim
  let frame' := {(a.after.packetFrame X.frame.count X.frame.triples X.frame.recipes l.zeroAddr (a.cube.stop+1)
    (Fintype.card (Vertex (a.cube.n+1)))) with width:=argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s}
  have correct : frame'=X.frame := by unfold frame'; rw [zeroAddr]; rfl
  have args := alloc.selectedOperands pub mac s mem X.visits a.id demand X.frame.triples X.frame.recipes (a.cube.stop+1)
    X.table frame vertices digits lower (by rw [zeroAddr]; omega) oneLo lits.2 report frameRoom room addr
    prepared.tableFit prepared.deck (zeroAddr ▸ prepared.zero) prepared.one prepared.banks before capacity
  exact args (by change frame'.resident _ _; rw [correct]; exact prepared.frame)
    (by change frame'.Fits _ _ _; rw [correct,←frame]; exact prepared.fits)
    (by change frame'.recipeAt _ _ _ _ _ _; rw [correct]; exact prepared.recipe)
    prepared.triples ⟨count,ct,table,dest,zeroAddr ▸ z,params⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalLocalPacketFinish.lean
section

/-! # A returning team's signed finish from its own received packet and reports -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks RoutingISA.Evaluator FiniteEvaluator
open TeamContraction TeamContraction.JointHeader TeamContraction.JointHeader.PositiveFields TeamContraction.ProcessorSlots
open Evaluator.ScheduleClock
open DiagonalTallyAllocation DiagonalTallyCellReports DiagonalTallyMaterialize DiagonalTallyRAM

variable {w reserve axes groups cap width : ℕ} (l : Layout) (A : StartupArena)
    (p : PositiveFields reserve axes groups cap l.cube.teams l.dim width)
    (pub : Arg → Word w) (owner : Fin l.cube.header.d → ℕ) (team : Fin l.cube.teams) (demand : ℕ)
    (data : Data l.cube.n l.cube.header.d l.cube.header.blocks l.cube.b l.cube.h l.cube.K l.cube.s)
    {banks : CellBanks.Layout} {rf : ReportLayout} (cs : List (ReportCell rf)) (q : ReportCursor)
    (allocation : ReportAllocation l.before l.after banks rf cs q)
    (mac : TeamOpcode.Macros w 8) (state : Bank w) (mem : Memory w)
local_atom "X" => gadgetLookup l pub owner team.val demand data
local_atom "raw" => rawAddress A reserve axes groups cap
local_atom "suffix" => l.after.suffixFrame (cellOperands cs q).length (X).frame.count rf.zeroAddr rf.parameters
local_atom "os" => cellOperands cs q++(suffix).packetOperands rf.frame (l.cube.stop+1)
  (fun i => l.id (((X).visits i).entry demand))
local_atom "ar" => l.after.arenaFor (os).length raw l.dim l.cube.teams team.val width
local_atom "claims" => fun (i : Fin l.cube.teams) (c : Fin l.dim) =>
  (claimWord (w:=w) (ar).frame p.tallyWords i.val c.val).val

include allocation

/-- On every locally accepting finish, the actual cube table and owned report
arrays first write their complete operand list. These operands and the checked
public header produce a local receipt, fixed output location and measured
write cost before the truth of any other team's private checks is known. -/
theorem localPacketFinish
    (bankStart : banks.bankStart=l.cube.cellBank) (bankCount : banks.cells=l.cube.cells)
    (bankStride : banks.stride=l.cube.cellStride) (zeroAddr : rf.zeroAddr=l.cube.stop)
    (frame : rf.frame=(pub 0).val) (parameter : rf.parameters=l.p.parameters)
    (frameAddr : (pub 0).val=A.frame) (gadget : rf.gadgets=l.p.report.gadgets)
    (header : HeaderSeed l p pub raw team.val mem) (packet : CubePacket.WordPrepared X l.id pub mem)
    (report : supplied mem (cellEnd cs q) q.descriptors (cellOperands cs q))
    (prior : (mem (rf.frame+35)).val=(cellOperands cs q).length)
    (vertices : (X).frame.count≤l.p.report.vertices)
    (digits : argumentWidth l.cube.n l.cube.b l.cube.h l.cube.K l.cube.s≤l.p.report.cubeWidth)
    (idCap : ∀ i, l.id (((X).visits i).entry demand)<rf.gadgets)
    (headerWidth : A.header=PositiveFields.width reserve axes groups cap l.cube.teams l.dim width)
    (placed : A.next≤l.cube.header.header) {u v k : ℕ} (endFit : l.endAddress w u v k<2^w)
    (teamsFit : l.cube.teams<2^w) (widthFit : width≤w) (wpos : 0<w)
    (z : Returns (finishExpansion signedOccurrences) pub mac state mem) :
    ∃ receipt : FinishInput team claims width pub mac state mem p.tallyWords,
      receipt.post=l.after ∧ receipt.raw=raw ∧ receipt.operands=os ∧
      (∀ k < l.after.start, k≠(pub 0).val+35 → receipt.selected k=mem k) ∧
      traceCost receipt.earlier ≤ selectedOperandsTicks (X).frame.count (X).frame.width ∧
      ∀ pubWords powers units, cs.length*(rf.gadgets+rf.gadgets*rf.countWidth) ≤ pubWords →
        teamWeighted cs ≤ powers → 1 ≤ units →
        (X).frame.count ≤ TeamRowClock.physicalCoefficient l.cube.n l.cube.b l.cube.h l.cube.K l.cube.s * units →
        traceCost z.val.1 ≤ cubeCoefficient l.cube.n l.cube.b l.cube.h l.cube.K l.cube.s (X).frame.width*units +
          64*(pubWords+powers+TeamRowClock.physicalCoefficient l.cube.n l.cube.b l.cube.h l.cube.K l.cube.s*units)+
          512*(l.cube.teams+1)*(l.dim+1)*(w+1) := by
  obtain ⟨frameFit,rawLo,rawHi,room,dimFit,localFit,_⟩ := finishSeedRoom l A headerWidth placed endFit
  rw [←frameAddr] at frameFit rawLo
  have fresh : l.after.fresh<2^w := (Nat.le_add_right l.after.fresh (2*l.after.bound.operands)).trans_lt localFit
  obtain ⟨es,s,mt,prepare,cost,_,source,count,fit,sep,kept⟩ :=
    gadgetOperands l pub owner team.val demand data allocation bankStart bankCount bankStride zeroAddr frame.symm
      mac state mem packet report prior (frame ▸ header.seed.words.1) (by rw [frame,parameter]; exact header.parameters)
      vertices digits (frame ▸ frameFit) fresh idCap (by rw [parameter,gadget]; exact dimFit.le)
  obtain ⟨r,post,base,ops,trace,stored⟩ := localFinishOfReturn team l.after pub mac state s mem mt es os p.tallyWords
    prepare header.seed (frame ▸ kept) frameFit rawLo rawHi room teamsFit widthFit wpos source (frame ▸ count)
    fit (frame ▸ sep) header.subtotal p.tallyWords_length p.tallyWords_width z
  refine ⟨r,post,base,ops,?_,trace ▸ cost,?_⟩
  · simpa only [stored,frame] using kept
  · intro pubWords powers units countFields weighted nonempty visited
    exact r.returned_phase cs q _ ops (fun _ => rfl) (trace ▸ cost) countFields weighted widthFit nonempty visited z

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end
