-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.CubeScatterRawArenaDelivery
import OAI.Computability.BorderVNP.RoutingISAScheduleClockRawRows
import OAI.Computability.BorderVNP.CubeScatterTransmissionInventory
import OAI.Computability.BorderVNP.CubeScatterReturnedOwnedViews
import OAI.Computability.BorderVNP.PackedNativeDemandCableCast
import OAI.Computability.BorderVNP.FiniteEvaluatorTaskReadback
import OAI.Computability.BorderVNP.RoutingISASignedPrepReportDirectory
import OAI.Computability.BorderVNP.FragmentDirectoryInputArena
import OAI.Computability.BorderVNP.DiagonalSignedPublicationPins
import OAI.Computability.BorderVNP.DiagonalDemandFreeOwner
import OAI.Computability.BorderVNP.DiagonalRegisteredOwnerCoordinates
import OAI.Computability.BorderVNP.CubeRouteScheduledGuard

-- OAI/Computability/BorderVNP/CubeScatterPhysicalDeclaration.lean
section

/-! # Actual native team histories give the distributed declaration checker -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open DiagonalTallyPacketEmit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}

/-- Raw declaration scans constructed from the successful shared writers, their
real received RAM, and the consecutive installer and owned-group returns on every
team. The only initial table is the decoded *advertised* declaration. -/
theorem SharedWriters.physical_scans (writer : SharedWriters f g src) (ar : CubeArena.Layout)
    (decl : LengthDeclaration ar.n ar.header.d) (group : Fin ar.header.d → Fin (R+1))
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (template : Frame) (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (count : ℕ)
    (banks : g.banks = ar.pairBase) (spacing : g.stride = ar.pairStride) (copies : 1 ≤ ar.K)
    (room : ∀ u, ar.ReplayRoom w (readings (H u).pub 0))
    (table : ∀ u, f.table = ar.table (readings (H u).pub 0) count)
    (atFrame : ∀ u, g.frame = readings (H u).pub 0)
    (words : ∀ u, ar.ScannerWords (readings (H u).pub 0) u.val decl.1.val (fun x => (group x).val) (readings (H u).pub) (src u) decl.2) :
    let layout := CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s
    let idBase := CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s
    (∀ u, CubeConstants.Fits layout w (readings (H u).pub 0) idBase id) →
    (∀ u, CubeConstants.Fields layout (readings (H u).pub 0) idBase (readings (H u).history.val.2.2)) →
    (∀ u, ∃ es out mem fs t mt, Runs (H u).pub (H u).macros (CubeConstants.install id)
      (H u).history.val.2.1 (H u).history.val.2.2 es out mem ∧
      Runs (H u).pub (H u).macros (ownedGroups ar.n ar.b ar.h ar.K ar.s) out mem fs t mt) →
    Nonempty (RawScans group (fun u => (H u).pub) (fun u => (H u).macros) decl
      (fun p => (f.receivedRows g group p).take (rowSelectorBits ar.n ar.header.d ar.header.blocks ar.K ar.h decl.1
        (Sym2.mk p.val.1 p.val.2))) ar.header.blocks ar.b ar.h ar.K ar.s) := by
  intro layout idBase fits fields stages
  choose es out mem fs t mt install scan using stages
  have initial (u : Fin (R+1)) := writer.scannerWords_after_install ar (readings (H u).pub 0) count decl.1.val u
    (fun x => (group x).val) decl.2 template id (table u) (atFrame u) (room u).primary (room u).axes (words u)
    (fits u) (fields u) (install u)
  have inputs (u : Fin (R+1)) := ar.rawInputs_of_words (readings (H u).pub 0) u.val decl copies
    (fun x => (group x).val) (H u).pub (mem u) (room u).axes (room u).alphabet (room u).payload
    (room u).positive (room u).primary (room u).stopFit (room u).fixedFit (room u).capFit (initial u)
  exact RawScans.of_physical inputs (fun u => writer.raw_arena_prefixes symbols u (mem u)
    (writer.raw_arena_views symbols u template id banks spacing (fits u) (fields u) (install u)))
    (fun u => ⟨out u,fs u,t u,mt u,scan u⟩)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterReturnedOwnedFamily.lean
section

/-! # Recovering the routed assignment from the returning native machines

The public minimum and all actual owned scans decode the raw shared rows.
The declaration now fixes the greedy schedule for the decoded selectors.
Replay then uses exactly the original owned entry memories, register banks,
and event lists. Its one recovered assignment accounts for the private tapes
and the final endpoint and vertex banks of those same runs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter
open TeamRows Scatter.Assignment DiagonalTallyPacketEmit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}

/-- The fitted physical inputs and consecutive returns from transmission, installation,
and the owned traversal. The last installer registers and memory are the actual
entry state of the runs recorded in `F`. -/
structure OwnedHandoff (f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins)
    (g : SharedRows.Layout) (src : Fin (R+1) → ℕ → ℕ) (ar : CubeArena.Layout)
    (decl : LengthDeclaration ar.n ar.header.d) (group : Fin ar.header.d → Fin (R+1))
    (template : Frame) (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (count : ℕ)
    (F : TeamRows.Returns (Fin (R+1)) ar w) : Prop where
  /-- The public argument bank is the one used by the completed transmission. -/
  pub : ∀ u, F.pub u = (H u).pub
  /-- The macro bank stays fixed between the two native stages. -/
  macros : ∀ u, F.macros u = (H u).macros
  /-- The row-view bank base and spacing agree with the scanner's allocation. -/
  banks : g.banks = ar.pairBase
  /-- The physical stride at every directed view. -/
  spacing : g.stride = ar.pairStride
  /-- Fitted arithmetic and scratch allocation of each team. -/
  room : ∀ u, ar.ReplayRoom w (readings (H u).pub 0)
  /-- The table checked by the actual returned delivery is the scanner's table. -/
  table : ∀ u, f.table = ar.table (readings (H u).pub 0) count
  /-- The returned primary frame is the physical shared writer's primary frame. -/
  frame : ∀ u, g.frame = readings (H u).pub 0
  /-- The shared writer's source contains the advertised declaration and owner words. -/
  source : ∀ u, ar.ScannerWords (readings (H u).pub 0) u.val decl.1.val (fun x => (group x).val)
    (readings (H u).pub) (src u) decl.2
  /-- Constant table entries and their physical placement fit the word width. -/
  fits : ∀ u, CubeConstants.Fits (CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s)
    w (readings (H u).pub 0) (CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s) id
  /-- Actual received memory contains the constant installer fields. -/
  fields : ∀ u, CubeConstants.Fields (CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s)
    (readings (H u).pub 0) (CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s)
    (readings (H u).history.val.2.2)
  /-- The actual installer path starts at the route's returned registers and RAM,
  and ends at the owned scanner's input registers and RAM. -/
  install : ∀ u, ∃ es, Runs (H u).pub (H u).macros (CubeConstants.install id)
    (H u).history.val.2.1 (H u).history.val.2.2 es (F.initialRegs u) (F.input u)

open private loads_congr from OAI.Computability.BorderVNP.CubeScatterPaddingLayout

/-- The native schedule's stored owner words agree with the least-load rule
on the advertised declaration itself, before any selector tuple is decoded. -/
theorem declared_owner_of_native_schedule {l : GroupWeights.Layout} {teams : TeamNative.Layout}
    {before after : ℕ → ℕ} (result : GroupWeights.ScheduleResult l teams before after)
    {a blocks b K h : ℕ} (advertised : LengthDeclaration a l.groups) {Data : Type*} [Fintype Data]
    (label : Fin l.cells → Label (a+1) l.groups) (recv : Data → Fin l.cells) (dataWidth : Data → ℕ)
    (image : GroupWeights.PhysicalImage l before blocks b K h advertised label recv dataWidth)
    (group : Fin l.groups → Fin (teams.r+1)) (stored : ∀ x, after (teams.owners+x.val) = (group x).val) :
    group = fun x => TeamNative.owner teams.r
      (declarationWeight blocks b K h advertised label recv dataWidth) x.val := by
  funext x
  apply Fin.ext
  rw [←stored x,result.owners x.val x.isLt]
  apply congrArg Fin.val
  apply congrArg firstMinimum
  apply loads_congr
  intro j hj
  have hk := hj.trans x.isLt
  exact (image.weight_eq ⟨j,hk⟩).trans (by simp [declarationWeight,hk])

variable (ar : CubeArena.Layout) (decl : LengthDeclaration ar.n ar.header.d)
variable {Cell Data : Type*} [Fintype Data]
variable (label : Cell → Label (ar.n+1) ar.header.d) (recv : Data → Cell) (dataWidth : Data → ℕ)

/-- Team ownership computed directly from the advertised row and incoming volumes. -/
def declaredTeam (R : ℕ) (x : Fin ar.header.d) : Fin (R+1) :=
  TeamNative.owner R (declarationWeight ar.header.blocks ar.b ar.K ar.h decl label recv dataWidth) x.val

private theorem declaredTeam_eq (shared : DeclaredShared ar.header.blocks ar.b ar.h ar.K ar.s decl) :
    declaredTeam ar decl label recv dataWidth R = greedyOwner R ar.b ar.s label recv dataWidth shared.1.val := by
  have actual := (passesLengths_iff ar.b ar.s shared.1.val decl).mp shared.1.property
  funext x
  simp only [declaredTeam,greedyOwner,actual]

variable (group : Fin ar.header.d → Fin (R+1))
variable (F : TeamRows.Returns (Fin (R+1)) ar w)
variable (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))

/-- A single assignment spells all original shared and private observations,
has their actual owner allocation and tape lengths, and satisfies the physical
trace, cost and endpoint conclusions for the original returning states. -/
structure ObservedOwned (raw : Symbols ar.header.d → List Bool)
    (q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners) : Prop where
  /-- The recovered selectors use the scheduler's original owner function. -/
  allocation : owners q.1 = group
  /-- Exact lengths of the original private tapes. -/
  lengths : ∀ u, (F.tape ar u).length = (teamPrivateKeys ar.b ar.s q.1 decl.1 group u).length
  /-- Exact raw common rows and chronological native choices. -/
  observed : Routed.Realizes owners Fin.valEmbedding (F.layout ar Fin.valEmbedding decl)
    (fun _ => ar.header.packetBase) (fun _ => ar.singleBank) q (F.observed ar decl raw)
  /-- The original returns provide the decoded endpoint banks and full traversal conclusions. -/
  recovered : TeamRows.Recovered ar owners Fin.valEmbedding F decl q

variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

private theorem recover_decoded (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    (shared : DeclaredShared ar.header.blocks ar.b ar.h ar.K ar.s decl)
    (emits : sharedWords decl shared = f.receivedRows g group)
    (scheduled : group = owners shared.1.val) :
    ∃! q, ObservedOwned ar decl group F owners (f.receivedRows g group) q := by
  choose _ install using handoff.install
  have inputs u := writer.replayInputs_after_install ar decl group symbols u template id count
      handoff.banks handoff.spacing (handoff.room u) (handoff.table u) (handoff.frame u) (handoff.source u)
      (handoff.fits u) (handoff.fields u) (install u)
  have room u : ar.ReplayRoom w (readings (F.pub u) 0) := handoff.pub u ▸ handoff.room u
  have words u := (inputs u).1
  have views u := (inputs u).2
  obtain ⟨sizes, q, ⟨hs,real,rec⟩, _⟩ :=
    F.recover ar owners Fin.valEmbedding decl (f.receivedRows g group) shared emits room f.word
      (fun u => by simpa only [handoff.pub, ←scheduled, Function.comp_def, Fin.valEmbedding, Function.Embedding.coeFn_mk] using words u)
      (fun u => by simpa only [handoff.pub, ←scheduled, Function.comp_def, Fin.valEmbedding, Function.Embedding.coeFn_mk] using views u)
  let z := F.observed ar decl (f.receivedRows g group)
  have accepts := Routed.accepts_of_decoded owners z shared emits sizes
  have unique := (Routed.accepts_iff_unique_dispatch owners Fin.valEmbedding (F.layout ar Fin.valEmbedding decl)
    (fun _ => ar.header.packetBase) (fun _ => ar.singleBank) (fun _ => rfl) (fun _ => rfl) z).mp accepts
  refine ⟨q,⟨hs ▸ scheduled.symm, ?_,real,rec⟩, fun q' h => unique.unique h.observed real⟩
  intro u
  rw [hs,scheduled]
  exact sizes u

/-- Decode the shared rows from the actual native header/minimum and team
returns, then reconstruct the unique greedy-owned private assignment on the
very same team histories. The scalar header hypotheses specify the locations
and word bounds of the actual instructions' operands. -/
theorem SharedWriters.recover_owned_family (writer : SharedWriters f g src)
    (scheduled : group = declaredTeam ar decl label recv dataWidth R)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F) (copies : 1 ≤ ar.K)
    (labels : ar.header.d^(ar.n+1) ≤ 2^w)
    (packets : Physical.Owned.packetTrials ar.n ar.header.d ar.header.blocks*(ar.h*ar.s) < 2^w)
    (dyn : HeaderDecode.Layout) {p : Arg → Word w} {mc : TeamOpcode.Macros w 8}
    {reg : Bank w} {m : Memory w} {es u mu fs out final}
    (decode : Runs p mc HeaderDecode.program reg m es u mu)
    (minimum : Runs p mc CubeLengths.minimum u mu fs out final)
    (fits : HeaderDecode.Fits dyn w) (atFrame : HeaderDecode.AtFrame dyn (readings p) (readings m))
    (primary : readings p 0+63 < 2^w) (header : dyn.header+12 < 2^w) (totalsRoom : dyn.totals+dyn.a ≤ 2^w)
    (separate : dyn.dense+dyn.entries ≤ dyn.totals ∨ dyn.totals+dyn.a ≤ dyn.dense)
    (sumRoom : dyn.d*dyn.d*dyn.cap < 2^w) (radix : dyn.d = ar.header.d) (axes : dyn.a = ar.n+1) :
    let l := CubeLengths.layout (readings p) (readings mu)
    CubeLengths.Fits w (readings p) (readings mu) → l.claimed = dyn.dense → l.totals = dyn.totals →
      l.coordinates = dyn.a → l.chosen = decl.1.val → CubeLengths.StoredRows (readings mu) l.claimed decl.2 →
      (∃! q, ObservedOwned ar decl group F (greedyOwner R ar.b ar.s label recv dataWidth) (f.receivedRows g group) q) ∧
        ∀ j : Fin (ar.n+1), readings mu (l.totals+j.val) = ∑ row, decl.2 row j := by
  intro l bounds claimed totals coords chosen stored
  obtain ⟨scans⟩ := writer.physical_scans ar decl group symbols template id count handoff.banks handoff.spacing
    copies handoff.room handoff.table handoff.frame handoff.source handoff.fits handoff.fields (fun u => by
      obtain ⟨events,install⟩ := handoff.install u
      exact ⟨events,F.initialRegs u,F.input u,F.events u,F.finalRegs u,F.output u,install,
        by simpa only [handoff.pub,handoff.macros] using F.path u⟩)
  obtain ⟨⟨shared,emits,_⟩,sums⟩ := writer.decode_raw_scheduled symbols scans labels packets (handoff.room anchor).capFit
    dyn decode minimum fits atFrame primary header totalsRoom separate sumRoom radix axes bounds claimed totals coords chosen stored
  exact ⟨recover_decoded ar decl group F _ writer symbols handoff shared emits
    (scheduled.trans (declaredTeam_eq ar decl label recv dataWidth shared)),sums⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFundedOwnerReindex.lean
section

/-! # Original ownership on the native report's reindexed cable directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical

variable {D C ne ne' np n d blocks K h : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (he : ne=ne')
    (port : P ↪ Fin np) (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site)
    (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ) (bounds : dir.DestinationBounds)

local notation3 (prettyPrint := false) "castEdge" => edge.trans (finCongr he).toEmbedding
local notation3 (prettyPrint := false) "recv[" e "]" => receiver N cell e port dir old live gap bounds
local notation3 (prettyPrint := false) "width[" e "]" => fun i : Fin (rows N cell e port dir old live gap).length =>
  (rows N cell e port dir old live gap)[i.val].width

/-- Reindexing the padded cable rectangle preserves the whole greedy
allocation. Both the incoming volumes and their receiver indices change
together with the dependent row list. -/
theorem greedyOwner_cast_cables (R b s : ℕ) (label : Fin C → Label (n+1) d) :
    greedyOwner (blocks:=blocks) (K:=K) (h:=h) R b s label recv[castEdge] width[castEdge] =
      greedyOwner R b s label recv[edge] width[edge] := by
  subst ne'
  rfl

end Packing.RoutingOutputs.NativeDemands

namespace TeamContraction

open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical _root_.OAI.Computability.BorderVNP.Cube.Scatter _root_.OAI.Computability.BorderVNP.Cube.Scatter.Assignment RoutingISA

/-- Transport the actual recorded route and its host-table read together.
The new assignment has precisely the selectors of the original assignment. -/
theorem reindexIssuedOwner {R w : ℕ} {ar : CubeArena.Layout}
    {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
    {family : TeamRows.Returns (Fin (R+1)) ar w} {raw : Symbols ar.header.d → List Bool}
    {registered native : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) →
      Fin ar.header.d → Fin (R+1)}
    {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) registered}
    {Cell : Type*} {oldLabel label : Cell → Label (ar.n+1) ar.header.d} {word : Cell → ℕ}
    (owners : registered=native) (labels : oldLabel=label)
    (original : ObservedOwned ar decl group family registered raw q)
    (read : ∀ c, word c=(registered q.1 (oldLabel c (chosen ar.b ar.s q.1))).val) :
    ∃ assigned : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) native,
      assigned.1=q.1 ∧ ObservedOwned ar decl group family native raw assigned ∧
      ∀ c, word c=(native assigned.1 (label c (chosen ar.b ar.s assigned.1))).val := by
  subst native label
  exact ⟨q,rfl,original,read⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReportedFundedOwnership.lean
section

/-! # The original and funded ownership reads on a single routed assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical _root_.OAI.Computability.BorderVNP.Cube.Scatter
open _root_.OAI.Computability.BorderVNP.Cube.Scatter.Assignment RoutingISA

/-- The registered packet's owner and the native owner use the same host
word on the actual selectors. The transported observation retains its
original team family, raw words, and assignment selectors. -/
theorem reportedFundedOwnership {R w : ℕ} {ar : CubeArena.Layout}
    {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
    {family : TeamRows.Returns (Fin (R+1)) ar w} {raw : Symbols ar.header.d → List Bool}
    {semantic original funded : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) →
      Fin ar.header.d → Fin (R+1)}
    {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) original}
    {selectors : Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h}
    {Cell : Type*} {packetLabel originalLabel : Cell → Label (ar.n+1) ar.header.d}
    (registered : semantic=original) (placed : semantic=funded) (names : packetLabel=originalLabel)
    (observed : ObservedOwned ar decl group family original raw q) (same : q.1=selectors)
    (word : Cell → ℕ) (read : ∀ c, word c=(original q.1 (originalLabel c (chosen ar.b ar.s q.1))).val) :
    (∀ c, word c=(semantic selectors (packetLabel c (chosen ar.b ar.s selectors))).val) ∧
    ∃ issued : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) funded,
      issued.1=selectors ∧ ObservedOwned ar decl group family funded raw issued ∧
      ∀ c, word c=(funded issued.1 (packetLabel c (chosen ar.b ar.s issued.1))).val := by
  subst selectors semantic originalLabel
  exact ⟨read,reindexIssuedOwner placed rfl observed read⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterReturnedOwnedDirectory.lean
section

/-! # The exact rank-indexed lookup column of the recovered physical assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator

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

/-- Actual installed scanner input of the one recovered assignment, on the real handoff state. -/
theorem SharedWriters.owned_setup (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q) (u : Fin (R+1)) :
    PhysicalSetup (l := F.layout ar Fin.valEmbedding decl u)
      (bankData q.2 ar.header.packetBase ar.singleBank) (Fin.valEmbedding ∘ owners q.1) ar.powerBase ar.vertexBase
      ar.publicBase (ar.header.header+13) (ar.header.header+13+ar.header.entries) decl.2 (F.pub u) (F.input u) := by
  obtain ⟨_,installed⟩ := handoff.install u
  obtain ⟨words,views⟩ := writer.replayInputs_after_install ar decl group symbols u template id count
    handoff.banks handoff.spacing (handoff.room u) (handoff.table u) (handoff.frame u) (handoff.source u)
    (handoff.fits u) (handoff.fields u) installed
  have room : ar.ReplayRoom w (readings (F.pub u) 0) := handoff.pub u ▸ handoff.room u
  exact ar.replaySetup owners Fin.valEmbedding q u (F.pub u) (F.input u) decl (f.receivedRows g group)
    receipt.observed.1 receipt.observed.2.1 room
    (by simpa only [handoff.pub,receipt.allocation,Function.comp_def,Fin.valEmbedding,Function.Embedding.coeFn_mk] using words)
    (by simpa only [handoff.pub,receipt.allocation,Function.comp_def,Fin.valEmbedding,Function.Embedding.coeFn_mk] using views)

/-- All real returned lookup triples, including their compact chronological ranks,
name the one recovered assignment. Its physically owned singleton and vertex words
and the entire higher constant deck reside in the same returned memory. -/
theorem SharedWriters.owned_readback (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q) (u : Fin (R+1)) :
    CubeTriple.Readback (l := F.layout ar Fin.valEmbedding decl u)
      (bankData q.2 ar.header.packetBase ar.singleBank) (Fin.valEmbedding ∘ owners q.1)
      ar.powerBase ar.vertexBase ar.publicBase (F.input u) (F.output u) := by
  have setup := writer.owned_setup symbols handoff receipt u
  obtain ⟨_,_,column⟩ := CubeTriple.native_return setup (F.path u)
  exact ⟨column.count,column.pointer,column.triples,(receipt.recovered.completion u).views,column.sourceWords,column.above⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterOwnedStaticWords.lean
section

/-! # Transporting all earlier geometry and public table words to the physical host scatter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator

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

/-- All source words below the public routing records that are outside the mutable
owned-group arrays survive the actual shared writer, transmission, constant installer,
and owned-group execution. This covers both the low geometric cable directory and the
higher public label, ordinal, pair and receiving-cell directories. -/
theorem SharedWriters.owned_output_static (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q)
    (u : Fin (R+1)) (x : ℕ) (before : x < ar.records) (extent : x < ar.header.header+13 ∨ ar.publicBase ≤ x)
    (emitter : x ≠ g.frame+13) (directory : x ≠ readings (F.pub u) 0+46) :
    readings (F.output u) x = src u x := by
  have old : F.output u x = F.input u x := by
    rcases extent with low | high
    · exact CubeTriple.native_return_low (writer.owned_setup symbols handoff receipt u) (F.path u) x low directory
    · exact (writer.owned_readback symbols handoff receipt u).above x high
  have region := ar.writer_order
  have stop : ar.records ≤ ar.stop := (Nat.le_add_right ..).trans (region.2.2.2.2.2.2.1.trans region.2.2.2.2.2.2.2)
  obtain ⟨_,install⟩ := handoff.install u
  have kept := TeamHistory.install_before (H u) (CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s)
    (CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s) id (handoff.fits u) (handoff.fields u) install x (before.trans_le stop)
  exact (congrArg Fin.val old).trans ((congrArg Fin.val kept).trans
    (writer.returned_static ar (readings (H u).pub 0) count (handoff.table u) u x before emitter))

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalExternalFragmentOwnedWords.lean
section

/-! # Actual delivered cell-bank words across the cube installer and owned-group scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator
open private detOfUnsigned from OAI.Computability.BorderVNP.FiniteDiagonalCubeMeanPlan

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

/-- Preserve the word delivered by the returning transmission, at any high
cell-bank address outside the entire fixed cube-constant deck. -/
theorem SharedWriters.owned_delivery_word (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q)
    (u : Fin (R+1)) (x : ℕ) (high : ar.publicBase ≤ x)
    (outside : x < ar.stop ∨ CubeConstants.arenaEnd ar.stop id ≤ x) :
    F.output u x = (H u).history.val.2.2 x := by
  refine ((writer.owned_readback symbols handoff receipt u).above x high).trans ?_
  obtain ⟨_,installed⟩ := handoff.install u
  let deck := CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s
  let base := CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s
  rcases outside with low | beyond
  · exact TeamHistory.install_before (H u) deck base id (handoff.fits u) (handoff.fields u) installed x low
  · have run := CubeConstants.install_run (H u).pub (H u).macros (H u).history.val.2.1 (H u).history.val.2.2
      deck base id (handoff.fits u) (handoff.fields u)
    have hit := (run.asTest (detOfUnsigned _ (CubeConstants.install_unsigned id).1)).sound installed
    have endIDs : base+(CubeConstants.ids id).length ≤ x := beyond
    have endRecipe : deck.recipes+(CubeConstants.recipes ar.n ar.b ar.h ar.K ar.s).length ≤ x :=
      (Nat.le_add_right base _).trans endIDs
    have after : ar.stop+2 ≤ x := (Nat.le_add_right _ _).trans endRecipe
    exact Fin.ext ((congrFun hit.2 x).trans (CubeConstants.image_outside deck base id _ x
      (by change x ≠ ar.stop; omega) (by change x ≠ ar.stop+1; omega) (.inr endRecipe) (.inr endIDs)))

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedPrepOwned.lean
section

/-! # The owned-group fiber on its actual common row words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment
open TeamContraction TeamRows Padding.Banks
open private owned_native from OAI.Computability.BorderVNP.DiagonalSelectedPhaseWindows

variable {w R : ℕ} (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (decl : LengthDeclaration ar.n ar.header.d) (raw : Symbols ar.header.d → List Bool)
    (pub : Fin (R+1) → Arg → Word w) (mac : Fin (R+1) → TeamOpcode.Macros w 8)
    (bank : Fin (R+1) → Bank w) (mem : Fin (R+1) → Memory w)

set_option quotPrecheck false in
local notation "Layout" => fun u : Fin (R+1) => ar.scanner (readings (pub u) 0) u.val decl.1.val ar.rowSelectorBits

/-- Actual owned-group histories starting after the cube constants have been installed. -/
abbrev OwnedRuns := ∀ u : Fin (R+1), Evaluator.Returns (TeamRows.ownedGroups ar.n ar.b ar.h ar.K ar.s)
  (pub u) (mac u) (bank u) (mem u)

/-- The joint scan, its physical bank outputs, and each team's original chronological trace. -/
def ownedHistory (z : OwnedRuns ar pub mac bank mem) : TeamRows.Returns (Fin (R+1)) ar w :=
  ⟨pub,mac,bank,mem,fun u => (z u).val.1,fun u => (z u).val.2.1,fun u => (z u).val.2.2,fun u => (z u).property⟩

/-- The two public parts of the encoding of an owned routed cube assignment. -/
abbrev Matching := {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners //
  (Routed.encode owners q).declaration=decl ∧ (Routed.encode owners q).shared=raw}

/-- True operand and arena conditions at the local scan entry, evaluated on
the specific complete assignment whose owned execution is being replayed. -/
def ownedFit (q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners) : Prop :=
  ∀ u : Fin (R+1), PhysicalSetup (l := Layout u)
    (bankData q.2 ar.header.packetBase ar.singleBank) (Fin.valEmbedding ∘ owners q.1) ar.powerBase ar.vertexBase
    ar.publicBase (ar.header.header+13) (ar.header.header+13+ar.header.entries) decl.2 (pub u) (mem u)

/-- On real physical input words, replay an assignment by its exact dispatcher tape.
The verified native computation constructs all the per-cell and vertex views. -/
theorem replay_owned (q : Matching ar owners decl raw) (ready : ownedFit ar owners decl pub mem q.val) :
    ∃ z : OwnedRuns ar pub mac bank mem, (ownedHistory ar pub mac bank mem z).observed ar decl raw = Routed.encode owners q.val := by
  have run (u : Fin (R+1)) := ownedGroups_physical_run (ready u) (mac u) (bank u)
  choose ev st m path tr _cost _image using run
  let z : OwnedRuns ar pub mac bank mem := fun u => ⟨(ev u,st u,m u),path u⟩
  refine ⟨z,Routed.Words.ext q.property.1.symm q.property.2.symm ?_⟩
  rw [Routed.encode_tapes owners Fin.valEmbedding Layout (fun _ => ar.header.packetBase)
    (fun _ => ar.singleBank) (fun _ => rfl) (fun _ => rfl)]
  funext u
  exact (tr u).2.1

/-- Every genuine owned-family return reads the private callback tapes of its
unique routed assignment. Conversely the installed physical operands run the
actual scanner once for every compatible assignment. -/
noncomputable def ownedEquiv
    (recover : ∀ z : OwnedRuns ar pub mac bank mem, ∃ q, ObservedOwned ar decl (owners q.1)
      (ownedHistory ar pub mac bank mem z) owners raw q)
    (ready : ∀ q : Matching ar owners decl raw, ownedFit ar owners decl pub mem q.val) :
    OwnedRuns ar pub mac bank mem ≃ Matching ar owners decl raw := by
  let F := ownedHistory ar pub mac bank mem
  let chosen (z : OwnedRuns ar pub mac bank mem) := (recover z).choose
  have encoded (z : OwnedRuns ar pub mac bank mem) : Routed.encode owners (chosen z) = (F z).observed ar decl raw :=
    (Routed.realizes_iff owners Fin.valEmbedding ((F z).layout ar Fin.valEmbedding decl)
      (fun _ => ar.header.packetBase) (fun _ => ar.singleBank) (fun _ => rfl) (fun _ => rfl) _ _).mp
      (recover z).choose_spec.observed
  let assign (z : OwnedRuns ar pub mac bank mem) : Matching ar owners decl raw :=
    ⟨chosen z,congrArg Routed.Words.declaration (encoded z),congrArg Routed.Words.shared (encoded z)⟩
  refine Equiv.ofBijective assign ⟨?_,?_⟩
  · intro x y eq
    have e : chosen x = chosen y := congrArg Subtype.val eq
    have obs := (encoded x).symm.trans ((congrArg (Routed.encode owners) e).trans (encoded y))
    funext u
    have tape := congrArg (fun z => z.tapes u) obs
    obtain ⟨he,hr,hm⟩ := DiagonalResidueRAM.unique_returns ((TeamRows.ownedGroups ..).program_tag_native (owned_native ..))
      (x u).property (y u).property (tail := []) (tail' := []) (congrArg (· ++ []) tape)
    exact Subtype.ext (Prod.ext he (Prod.ext hr hm))
  · intro q
    obtain ⟨z,obs⟩ := replay_owned ar owners decl raw pub mac bank mem q (ready q)
    have eq := (encoded z).trans obs
    have inj : Function.Injective (Routed.encode (b := ar.b) (s := ar.s) owners) := by
      intro x y he
      exact (Routed.wordsEquiv owners ar.b ar.s).injective (Subtype.ext he)
    exact ⟨z,Subtype.ext (inj eq)⟩

/-- The native tape, routed row words, physical end banks, real word-level
completion and cost bounds of the assignment selected by the bijection. -/
theorem ownedEquiv_receipt
    (recover : ∀ z : OwnedRuns ar pub mac bank mem, ∃ q, ObservedOwned ar decl (owners q.1)
      (ownedHistory ar pub mac bank mem z) owners raw q)
    (ready : ∀ q : Matching ar owners decl raw, ownedFit ar owners decl pub mem q.val)
    (z : OwnedRuns ar pub mac bank mem) :
    let q := (ownedEquiv ar owners decl raw pub mac bank mem recover ready z).val
    ObservedOwned ar decl (owners q.1) (ownedHistory ar pub mac bank mem z) owners raw q :=
  (recover z).choose_spec

/-- The decoded assignment reproduces the original common rows and each team's
actual private callback tape, including the declared axis and all row totals. -/
theorem ownedEquiv_observed
    (recover : ∀ z : OwnedRuns ar pub mac bank mem, ∃ q, ObservedOwned ar decl (owners q.1)
      (ownedHistory ar pub mac bank mem z) owners raw q)
    (ready : ∀ q : Matching ar owners decl raw, ownedFit ar owners decl pub mem q.val)
    (z : OwnedRuns ar pub mac bank mem) :
    Routed.encode owners (ownedEquiv ar owners decl raw pub mac bank mem recover ready z).val =
      (ownedHistory ar pub mac bank mem z).observed ar decl raw := by
  let F := ownedHistory ar pub mac bank mem z
  change Routed.encode owners (recover z).choose=F.observed ar decl raw
  exact (Routed.realizes_iff owners Fin.valEmbedding (F.layout ar Fin.valEmbedding decl)
    (fun _ => ar.header.packetBase) (fun _ => ar.singleBank) (fun _ => rfl) (fun _ => rfl) _ _).mp
      (recover z).choose_spec.observed

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedPrepOwnedPhysical.lean
section

/-! # Genuine all-team ownership at the output of transmission and the constant installer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment
open DiagonalTallyPacketEmit


variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : Routing.WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}

variable (ar : CubeArena.Layout) (decl : LengthDeclaration ar.n ar.header.d)
    {Cell Data : Type*} [Fintype Data]
    (label : Cell → Label (ar.n+1) ar.header.d) (recv : Data → Cell) (dataWidth : Data → ℕ)
    (group : Fin ar.header.d → Fin (R+1)) (template : Frame)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (count : ℕ)

local notation "owners" => greedyOwner R ar.b ar.s label recv dataWidth
set_option quotPrecheck false in
local notation "pub" => fun u : Fin (R+1) => (H u).pub
set_option quotPrecheck false in
local notation "mac" => fun u : Fin (R+1) => (H u).macros
local notation "pack" => CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s
local notation "idBase" => CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s

/-- These premises consist of the true routed buffers, the installed constant operands,
and the decoded declaration and least-coordinate checks. The program itself constructs
every assignment's native history and recovers the original assignment on every return. -/
noncomputable def SharedWriters.physicalOwnedEquiv (writer : SharedWriters f g src)
    (scheduled : group = declaredTeam ar decl label recv dataWidth R)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (banks : g.banks=ar.pairBase) (spacing : g.stride=ar.pairStride)
    (room : ∀ u, ar.ReplayRoom w (readings (H u).pub 0)) (table : ∀ u, f.table=ar.table (readings (H u).pub 0) count)
    (fp : ∀ u, g.frame=readings (H u).pub 0)
    (source : ∀ u, ar.ScannerWords (readings (H u).pub 0) u.val decl.1.val (fun x => (group x).val)
      (readings (H u).pub) (src u) decl.2)
    (fit : ∀ u, CubeConstants.Fits pack w (readings (H u).pub 0) idBase id)
    (fields : ∀ u, CubeConstants.Fields pack (readings (H u).pub 0) idBase (readings (H u).history.val.2.2))
    (installed : ∀ u, Evaluator.Returns (CubeConstants.install id) (H u).pub (H u).macros
      (H u).history.val.2.1 (H u).history.val.2.2)
    (copies : 1 ≤ ar.K) (labels : ar.header.d^(ar.n+1) ≤ 2^w)
    (packets : Physical.Owned.packetTrials ar.n ar.header.d ar.header.blocks*(ar.h*ar.s) < 2^w)
    (dyn : HeaderDecode.Layout) {p : Arg → Word w} {mc : TeamOpcode.Macros w 8}
    {reg : Bank w} {m : Memory w} {es u mu fs out final}
    (decode : Runs p mc HeaderDecode.program reg m es u mu)
    (minimum : Runs p mc CubeLengths.minimum u mu fs out final)
    (fits : HeaderDecode.Fits dyn w) (atFrame : HeaderDecode.AtFrame dyn (readings p) (readings m))
    (primary : readings p 0+63 < 2^w) (header : dyn.header+12 < 2^w) (totalsRoom : dyn.totals+dyn.a ≤ 2^w)
    (separate : dyn.dense+dyn.entries ≤ dyn.totals ∨ dyn.totals+dyn.a ≤ dyn.dense)
    (sumRoom : dyn.d*dyn.d*dyn.cap < 2^w) (radix : dyn.d = ar.header.d) (axes : dyn.a = ar.n+1)
    (bounds : CubeLengths.Fits w (readings p) (readings mu))
    (claimed : (CubeLengths.layout (readings p) (readings mu)).claimed=dyn.dense)
    (totals : (CubeLengths.layout (readings p) (readings mu)).totals=dyn.totals)
    (coords : (CubeLengths.layout (readings p) (readings mu)).coordinates=dyn.a)
    (chosen : (CubeLengths.layout (readings p) (readings mu)).chosen=decl.1.val)
    (stored : CubeLengths.StoredRows (readings mu) dyn.dense decl.2) :
    OwnedRuns ar pub mac (fun u => (installed u).val.2.1) (fun u => (installed u).val.2.2) ≃
      Matching ar owners decl (f.receivedRows g group) := by
  let regs u := (installed u).val.2.1
  let mem u := (installed u).val.2.2
  apply ownedEquiv ar owners decl (f.receivedRows g group) pub mac regs mem
  · intro z
    let F := ownedHistory ar pub mac regs mem z
    have handoff : OwnedHandoff f g src ar decl group template id count F :=
      ⟨fun _ => rfl,fun _ => rfl,banks,spacing,room,table,fp,source,fit,fields,
        fun u => ⟨_,(installed u).property⟩⟩
    obtain ⟨⟨q,obs,_⟩,_⟩ := writer.recover_owned_family ar decl label recv dataWidth group F
      scheduled symbols handoff copies labels packets dyn decode minimum fits atFrame primary header
      totalsRoom separate sumRoom radix axes bounds claimed totals coords chosen (claimed.symm ▸ stored)
    exact ⟨q,obs.allocation.symm ▸ obs⟩
  · intro q u
    have shape : Routed.trueDeclaration ar.b ar.s q.val.1=decl := q.property.1
    have equal := declaredTeam_eq (R := R) ar (Routed.trueDeclaration ar.b ar.s q.val.1) label recv dataWidth
      (Routed.physicalShared owners q.val)
    have assigned : group=owners q.val.1 := scheduled.trans
      ((congrArg (fun x => declaredTeam ar x label recv dataWidth R) shape).symm.trans equal)
    have emits := (Routed.encode_shared owners q.val).symm.trans q.property.2
    obtain ⟨words,views⟩ := writer.replayInputs_after_install ar decl group symbols u template id count
      banks spacing (room u) (table u) (fp u) (source u) (fit u) (fields u) (installed u).property
    exact ar.replaySetup owners Fin.valEmbedding q.val u (H u).pub (mem u) decl (f.receivedRows g group)
      shape emits (room u) (by simpa only [assigned,Function.comp_def,Fin.valEmbedding,Function.Embedding.coeFn_mk] using words)
      (by simpa only [assigned,Function.comp_def,Fin.valEmbedding,Function.Embedding.coeFn_mk] using views)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/RoutingISASignedPrepInputCut.lean
section

/-! # The ownership and report cuts inside the genuine signed cell-input builder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube DiagonalTallyCellReports
open private simultaneous from OAI.Computability.BorderVNP.FragmentDirectoryInputArena

variable {n b h K symbols w : ℕ} (id : TableEntry n b h K symbols → ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) {s : Bank w} {m : Memory w}

/-- The constant installer takes no choices. Its fitted real return fixes the
owned scanner's initial state for all possible subsequent local continuations. -/
noncomputable def inputCut (c : Returns (CubeConstants.install id) pub mac s m) :
    Returns (signedInputs id (TeamRows.ownedGroups n b h K symbols)) pub mac s m ≃
      (Σ o : Returns (TeamRows.ownedGroups n b h K symbols) pub mac c.val.2.1 c.val.2.2,
        LocalTail pub mac o.val.2.1 o.val.2.2) := by
  let next (x : Returns (CubeConstants.install id) pub mac s m) :=
    Σ o : Returns (TeamRows.ownedGroups n b h K symbols) pub mac x.val.2.1 x.val.2.2,
      LocalTail pub mac o.val.2.1 o.val.2.2
  have empty : c.val.1.flatMap TeamRAM.Event.choices=[] := List.flatMap_eq_nil_iff.mpr fun e he =>
    (c.property.unsigned_events (CubeConstants.install_unsigned id).1 e he).1
  have once : next c ≃ (Σ x, next x) := Equiv.ofBijective (Sigma.mk c) ⟨
    fun _ _ eq => eq_of_heq (Sigma.mk.inj eq).2,
    fun ⟨x,y⟩ => by
      obtain rfl := return_eq_of_empty pub mac ((CubeConstants.install id).nativeOnly_of_unsigned
        (CubeConstants.install_unsigned id).1) c x empty
      exact ⟨y,rfl⟩⟩
  exact (inputVisitsEquiv id pub mac _ s m).symm.trans once.symm

variable {U : Type*} (pubs : U → Arg → Word w) (macs : U → TeamOpcode.Macros w 8)
    (regs : U → Bank w) (memory : U → Memory w)

/-- The joint cell-input builder is indexed by its true all-team owned-group
histories. The local tails start at each original resulting memory. -/
noncomputable def jointInputCut
    (c : ∀ u, Returns (CubeConstants.install id) (pubs u) (macs u) (regs u) (memory u)) :
    ((u : U) → Returns (signedInputs id (TeamRows.ownedGroups n b h K symbols)) (pubs u) (macs u) (regs u) (memory u)) ≃
      (Σ z : (u : U) → Returns (TeamRows.ownedGroups n b h K symbols) (pubs u) (macs u) (c u).val.2.1 (c u).val.2.2,
        (u : U) → LocalTail (pubs u) (macs u) (z u).val.2.1 (z u).val.2.2) :=
  (Equiv.piCongrRight fun u => inputCut id (pubs u) (macs u) (c u)).trans simultaneous

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalOwnedVisitReconstruction.lean
section

/-! # Chronological readback of a rebuilt signed preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube

variable {w dim b h K s : ℕ} (id : TableEntry dim b h K s → ℕ)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {start : Bank w} {initial : Memory w}

/-- Replaying a fitted public schedule, the original routed RAM and the
owned reconstruction returns exactly the seven physical visits, including
their complete intermediate register files and memories. -/
theorem visits_rebuilt (sched : Returns (schedule dim K h) pub mac start initial)
    (empty : sched.val.1.flatMap TeamRAM.Event.choices=[])
    (r : Returns route pub mac sched.val.2.1 sched.val.2.2)
    (c : Returns (CubeConstants.install id) pub mac r.val.2.1 r.val.2.2)
    (o : Returns (TeamRows.ownedGroups dim b h K s) pub mac c.val.2.1 c.val.2.2)
    (tail : LocalTail pub mac o.val.2.1 o.val.2.2) :
    (visitsEquiv id pub mac start initial).symm
      ((fixedScheduleEquiv id sched empty) ⟨r,(inputCut id pub mac c).symm ⟨o,tail⟩⟩) =
      ⟨sched,r,c,o,tail.1,tail.2.1,tail.2.2⟩ := by
  apply (visitsEquiv id pub mac start initial).injective
  rw [Equiv.apply_symm_apply]
  rfl

/-- The projected route and owned-run state omit the dependent type of the
following reports. They suffice for transporting the public scanner receipts. -/
theorem visits_rebuilt_observation (sched : Returns (schedule dim K h) pub mac start initial)
    (empty : sched.val.1.flatMap TeamRAM.Event.choices=[])
    (r : Returns route pub mac sched.val.2.1 sched.val.2.2)
    (c : Returns (CubeConstants.install id) pub mac r.val.2.1 r.val.2.2)
    (o : Returns (TeamRows.ownedGroups dim b h K s) pub mac c.val.2.1 c.val.2.2)
    (tail : LocalTail pub mac o.val.2.1 o.val.2.2) :
    let full := (fixedScheduleEquiv id sched empty) ⟨r,(inputCut id pub mac c).symm ⟨o,tail⟩⟩
    let vis := (visitsEquiv id pub mac start initial).symm full
    (vis.routing.val,vis.constants.val,vis.owned.val)=(r.val,c.val,o.val) :=
  congrArg (fun v : Visits id pub mac start initial => (v.routing.val,v.constants.val,v.owned.val))
    (visits_rebuilt id sched empty r c o tail)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeScatterReturnedOwnedDeck.lean
section

/-! # Genuine field-deck contents and allocated lookup pointers at the owned entry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator
open private detOfUnsigned from OAI.Computability.BorderVNP.FiniteDiagonalCubeMeanPlan

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {T : TeamRows.Returns (Fin (R+1)) ar w}
variable {template : Frame} {count : ℕ} {F : Type*} [Fintype F]
variable (table : TableEntry ar.n ar.b ar.h ar.K ar.s → F)

/-- The actual natural-word installer in the route-to-owned handoff determines the fixed
lookup words, independently of the number of packet vertices on this team. -/
theorem OwnedHandoff.installed_words {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    (handoff : OwnedHandoff f g src ar decl group template id count T)
    (u : Fin (R+1)) (lookupFrame : Frame) :
    CubeDeck.WordsAt lookupFrame ar.stop id (readings (T.input u)) := by
  let layout := CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s
  let base := CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s
  let hist := H u
  obtain ⟨_,installed⟩ := handoff.install u
  have test := CubeConstants.install_run hist.pub hist.macros hist.history.val.2.1 hist.history.val.2.2
    layout base id (handoff.fits u) (handoff.fields u)
  have det := detOfUnsigned _ (CubeConstants.install_unsigned id).1
  have image := ((test.asTest det).sound installed).2
  have values := CubeConstants.image_values layout id (readings hist.history.val.2.2) (handoff.fits u) rfl rfl
  have deck : CubeDeck.WordsAt template ar.stop id (readings (T.input u)) := by
    change readings (T.input u) = CubeConstants.image layout base id (readings hist.history.val.2.2) at image
    rw [image]; exact ⟨values.1,values.2.1,values.2.2.1,values.2.2.2⟩
  exact CubeDeck.WordsAt.preserve template ar.stop id deck lookupFrame (fun _ _ _ => rfl)

/-- Read back the finite field framing from its actual native initializer. -/
theorem OwnedHandoff.installed_deck
    (handoff : OwnedHandoff f g src ar decl group template (CubeDeck.entry table) count T)
    (u : Fin (R+1)) (lookupFrame : Frame) :
    CubeDeck.At table lookupFrame ar.stop (readings (T.input u)) := handoff.installed_words u lookupFrame

omit [Fintype F] in
/-- Transfer a physical primary frame word through the shared writer, real transmission,
and native constant installation. The emitter publishes its count at slot thirteen. -/
theorem SharedWriters.owned_input_word (writer : SharedWriters f g src) {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    (handoff : OwnedHandoff f g src ar decl group template id count T) (u : Fin (R+1))
    (j : ℕ) (bounded : j < 112) (separate : j ≠ 13) :
    readings (T.input u) (readings (T.pub u) 0+j) = src u (readings (T.pub u) 0+j) := by
  rw [handoff.pub]
  let frame := readings (H u).pub 0
  have before : frame+j < ar.header.header := (Nat.add_lt_add_left bounded frame).trans_le (handoff.room u).primary
  obtain ⟨_,install⟩ := handoff.install u
  let l := ar.scanner frame u.val decl.1.val ar.rowSelectorBits
  have cell : frame+j ∈ TeamRowSources.source l ar.powerBase ar.n :=
    TeamRowSources.primary (l := l) bounded
  have installed := TeamHistory.install_scanner_source (H u) ar u.val decl.1.val ar.rowSelectorBits template id
    (handoff.room u).primary (handoff.room u).axes (handoff.fits u) (handoff.fields u) install _ cell
  have old := writer.returned_static ar frame count (handoff.table u) u (frame+j)
    (before.trans_le (Evaluator.secondary_le_records ar)) (by rw [handoff.frame]; exact Nat.add_left_cancel.mt separate)
  exact (congrArg Fin.val installed).trans old

/-- Five scalar lookups determined by the allocation of the task and operand arrays.
The pointer to the actual owned triples and the four installed deck pointers are
provided separately by the returned route and the native constant initializer. -/
structure LookupPointers (frame : Frame) (dst base : ℕ) (m : ℕ → ℕ) : Prop where
  descriptors : m (base+45) = frame.descriptors
  destination : m (base+71) = dst
  references : m (base+80) = frame.refs
  width : m (base+83) = frame.width
  vertices : m (base+84) = frame.vertices

/-- The actual constant installer and real sender metadata provide all boot conditions
for reading the recovered field cube in the owned scanner's memory. -/
theorem SharedWriters.owned_word_boot {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} (writer : SharedWriters f g src)
    (handoff : OwnedHandoff f g src ar decl group template id count T)
    (u : Fin (R+1)) (frame : Frame) (dst : ℕ)
    (triples : frame.triples = ar.vertexBase) (recipe : frame.recipes = ar.stop+2)
    (zero : frame.zeroAddr = ar.stop) (one : frame.oneAddr = ar.stop+1) :
    let pub := T.pub u
    let mem := T.input u
    LookupPointers frame dst (readings pub 0) (src u) →
      CubeDeck.WordsAt frame ar.stop id (readings mem) ∧
      Frame.resident {frame with count := readings mem (readings pub 0+46)} (readings pub) (readings mem) ∧
      readings mem (readings pub 0+47) = CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s ∧
      readings mem (readings pub 0+71) = dst := by
  intro pub mem ptr
  have got (j : ℕ) (bound : j < 112) (other : j ≠ 13) := writer.owned_input_word handoff u j bound other
  let hist := H u
  let fr := readings hist.pub 0
  obtain ⟨_,install⟩ := handoff.install u
  have prev (j : ℕ) (bound : j < 112) : readings mem (readings pub 0+j) = readings hist.history.val.2.2 (fr+j) := by
    have cell : fr+j ∈ TeamRowSources.source (ar.scanner fr u.val decl.1.val ar.rowSelectorBits) ar.powerBase ar.n :=
      TeamRowSources.primary (l := ar.scanner fr u.val decl.1.val ar.rowSelectorBits) bound
    have preserved := TeamHistory.install_scanner_source hist ar u.val decl.1.val ar.rowSelectorBits template id
      (handoff.room u).primary (handoff.room u).axes (handoff.fits u) (handoff.fields u) install _ cell
    dsimp only [pub]; rw [handoff.pub]; exact congrArg Fin.val preserved
  obtain ⟨z,o,rec,ids⟩ := handoff.fields u
  have vertex : src u (readings pub 0+78) = ar.vertexBase := by
    dsimp only [pub]; rw [handoff.pub]; exact (handoff.source u).triples
  exact ⟨handoff.installed_words u frame,⟨rfl,(got 78 (by decide) (by decide)).trans (vertex.trans triples.symm),
    (prev 79 (by decide)).trans (rec.trans recipe.symm),(got 80 (by decide) (by decide)).trans ptr.references,
    (got 45 (by decide) (by decide)).trans ptr.descriptors,(prev 81 (by decide)).trans (z.trans zero.symm),
    (prev 82 (by decide)).trans (o.trans one.symm),(got 83 (by decide) (by decide)).trans ptr.width,
    (got 84 (by decide) (by decide)).trans ptr.vertices⟩,(prev 47 (by decide)).trans ids,
    (got 71 (by decide) (by decide)).trans ptr.destination⟩

/-- Physical lookup pointers and deck for the field-framed specialization. -/
theorem SharedWriters.owned_lookup_boot (writer : SharedWriters f g src)
    (handoff : OwnedHandoff f g src ar decl group template (CubeDeck.entry table) count T)
    (u : Fin (R+1)) (frame : Frame) (dst : ℕ)
    (triples : frame.triples = ar.vertexBase) (recipe : frame.recipes = ar.stop+2)
    (zero : frame.zeroAddr = ar.stop) (one : frame.oneAddr = ar.stop+1) :
    let pub := T.pub u
    let mem := T.input u
    LookupPointers frame dst (readings pub 0) (src u) →
      CubeDeck.At table frame ar.stop (readings mem) ∧
      Frame.resident {frame with count := readings mem (readings pub 0+46)} (readings pub) (readings mem) ∧
      readings mem (readings pub 0+47) = CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s ∧
      readings mem (readings pub 0+71) = dst :=
  writer.owned_word_boot handoff u frame dst triples recipe zero one

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorSignedLookupPointers.lean
section

/-! # Lookup pointers decoded from the signed task extension

The ordinary boot installs the allocated lookup arrays and the fixed cube deck
operands at their addressed frame positions. The end of the allocation bounds
the addresses and both dimensions of the fixed recipe.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open DiagonalTallyPacketEmit

/-- A pass preserving the five lookup words preserves the allocated lookup pointers. -/
theorem LookupPointers.transfer {f : Frame} {dst base : ℕ} {m m' : ℕ → ℕ}
    (ptr : LookupPointers f dst base m)
    (keep : ∀ j ∈ [45, 71, 80, 83, 84], m' (base + j) = m (base + j)) :
    LookupPointers f dst base m' :=
  ⟨(keep 45 (by decide)).trans ptr.descriptors, (keep 71 (by decide)).trans ptr.destination,
    (keep 80 (by decide)).trans ptr.references, (keep 83 (by decide)).trans ptr.width,
    (keep 84 (by decide)).trans ptr.vertices⟩

end TeamContraction

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyPacketEmit
open DiagonalTallyAllocation TeamContraction
open private lookup_order from OAI.Computability.BorderVNP.CubeScatterReturnedOwnedViews

variable {w : ℕ} (l : Layout)

local notation "digits" => argumentWidth l.cube.n l.cube.b l.cube.h l.cube.K l.cube.s
local notation "idBase" => CubeConstants.idBase l.cube.stop l.cube.n l.cube.b l.cube.h l.cube.K
  l.cube.s

private theorem deck_room (room : l.after.packed ≤ 2 ^ w) :
    idBase + 2 ^ digits < 2 ^ w := by
  obtain ⟨_, _, _, _, _, before, after⟩ := lookup_order l
  have h : l.after.lookupRows < l.after.packed := by
    dsimp only [AfterTasks.packed, AfterTasks.ids, AfterTasks.lookupRefs]
    omega
  have deck := (before.trans after).trans_lt (h.trans_le room)
  simpa only [CubeConstants.arenaEnd, CubeConstants.ids, List.length_ofFn] using deck

private theorem read_field (frame raw team subtotal : ℕ) (mem : Memory w)
    (old : Fin 81 → Word w) (i : Fin 81) {value : ℕ}
    (encoded : (l.extension raw team subtotal old i).val = value % (2 ^ w))
    (fit : value < 2 ^ w) :
    readings (ExtendedFrame.installed mem frame (l.extension raw team subtotal old))
      (frame + (31 + i.val)) = value := by
  rw [← Nat.add_assoc, readings, ExtendedFrame.installed_at, encoded, Nat.mod_eq_of_lt fit]

/-- The ordinary extension supplies the actual descriptor, destination and reference
bases and the two finite lookup dimensions, for every choice of untouched frame words. -/
theorem Layout.lookupPointers_at_boot (count frame raw team subtotal : ℕ) (mem : Memory w)
    (old : Fin 81 → Word w) (room : l.after.packed ≤ 2 ^ w) :
    LookupPointers (l.lookupFrame count) l.after.ids frame
      (readings (ExtendedFrame.installed mem frame (l.extension raw team subtotal old))) := by
  have ids : l.after.ids < 2 ^ w := by
    dsimp only [AfterTasks.packed] at room
    omega
  have refs : l.after.lookupRefs < 2 ^ w := (Nat.le_add_right ..).trans_lt ids
  have rows : l.after.lookupRows < 2 ^ w := (Nat.le_add_right ..).trans_lt refs
  have bound : 2 ^ digits < 2 ^ w := (Nat.le_add_left ..).trans_lt (deck_room l room)
  have width : digits < 2 ^ w := Nat.lt_two_pow_self.trans bound
  have vertex : Fintype.card (Vertex (l.cube.n + 1)) < 2 ^ w :=
    (Nat.le_pow_clog (by decide) _).trans_lt ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (show Nat.clog 2 (Fintype.card (Vertex (l.cube.n + 1))) ≤ digits by
        unfold argumentWidth
        omega)).trans_lt bound)
  exact ⟨read_field l frame raw team subtotal mem old 14 rfl rows,
    read_field l frame raw team subtotal mem old 40 rfl ids,
    read_field l frame raw team subtotal mem old 49 rfl refs,
    read_field l frame raw team subtotal mem old 52 (Nat.mod_mod ..) width,
    read_field l frame raw team subtotal mem old 53 (Nat.mod_mod ..) vertex⟩

/-- The same extension supplies the four input pointers used by the native
constant installer for the fixed field deck. -/
theorem Layout.constantFields_at_boot (template : Frame) (frame raw team subtotal : ℕ)
    (mem : Memory w) (old : Fin 81 → Word w) (room : l.after.packed ≤ 2 ^ w) :
    CubeConstants.Fields
      (CubeConstants.inArena template l.cube.stop l.cube.n l.cube.b l.cube.h l.cube.K l.cube.s)
      frame idBase
      (readings (ExtendedFrame.installed mem frame (l.extension raw team subtotal old))) := by
  have deck := deck_room l room
  have base : idBase < 2 ^ w := (Nat.le_add_right ..).trans_lt deck
  have lo : l.cube.stop + 2 ≤ idBase := Nat.le_add_right ..
  dsimp only [CubeConstants.Fields, CubeConstants.inArena]
  exact ⟨read_field l frame raw team subtotal mem old 50 (Nat.mod_mod ..) (by omega),
    read_field l frame raw team subtotal mem old 51 (Nat.mod_mod ..) (by omega),
    read_field l frame raw team subtotal mem old 48 (Nat.mod_mod ..) (by omega),
    read_field l frame raw team subtotal mem old 16 (Nat.mod_mod ..) base⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyGadgetReadback.lean
section

/-! # Raw gadget position lookup from the signed evaluator's owned cube receipts -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks DiagonalTallyPacketEmit
open VPVNP.BurstRAM FiniteEvaluator

variable {w : ℕ} (a : Layout) (pub : Arg → Word w) (owner : Fin a.cube.header.d → ℕ) (team demand : ℕ)
variable (A : Data a.cube.n a.cube.header.d a.cube.header.blocks a.cube.b a.cube.h a.cube.K a.cube.s)

local notation "cnt" => List.length (CubeVisits.teamList A.axis a.cube.header.blocks owner team)
local notation "scan" => a.cube.scanner (Fin.val (pub 0)) team A.axis.val a.cube.rowSelectorBits
local notation "fr" => a.lookupFrame cnt
local notation "actual" => CubeTriple.visits (l:=scan) A owner
local notation "ptr" => CubeConstants.idBase a.cube.stop a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s

/-- The natural-word input stores each gadget's actual position ID and the three words
for each visited corner in the team's native order. -/
noncomputable def gadgetLookup : CubePacket.Inputs a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s ℕ :=
  CubeDeck.inputs a.id fr a.cube.stop actual a.after.ids demand

/-- Read the true finite recipe and arbitrary gadget ID words installed by the native
constant program. Every owned-vertex argument is provided by the same physical
return, in the exact order in which its triples were written. -/
theorem wordPrepared_after_owned (original out : Memory w)
    (receipt : CubeTriple.Readback (l:=scan) A owner a.cube.powerBase a.cube.vertexBase a.cube.publicBase original out)
    (installed : CubeDeck.WordsAt fr a.cube.stop a.id (readings original))
    (initial : DiagonalTallyPacketEmit.Frame.resident {fr with count:=readings original ((pub 0).val+46)}
      (readings pub) (readings original))
    (tablePtr : (original ((pub 0).val+47)).val=ptr) (idPtr : (original ((pub 0).val+71)).val=a.after.ids)
    (packet : A.packetBase=a.cube.header.packetBase) (capacity : cnt ≤ a.cube.vertexCap)
    (reserved : cnt ≤ a.p.report.vertices)
    (digits : argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s ≤ a.p.report.cubeWidth)
    (primary : (pub 0).val+112 ≤ a.cube.header.header) (word : a.after.packed ≤ 2^w) :
    CubePacket.WordPrepared (gadgetLookup a pub owner team demand A) a.id pub out := by
  have place : a.cube.publicBase ≤ a.cube.stop := by
    have parts := a.cube.separated
    have pairs : a.cube.pairBase ≤ a.cube.cellBank := Nat.le_add_right ..
    exact parts.2.2.2.1.trans (pairs.trans parts.2.2.2.2.2)
  have deck := CubeDeck.WordsAt.preserve fr a.cube.stop a.id installed fr
    (fun k lo _ => congrArg Fin.val (receipt.above k (place.trans lo)))
  have resident := receipt.resident fr (pub:=pub) rfl rfl initial
  obtain ⟨frameRoom,tableRoom,tripleRoom,bankRoom,outputRoom,separate,idRoom⟩ :=
    a.lookup_rooms A packet capacity reserved digits primary word
  apply CubeDeck.wordPrepared a.id fr a.cube.stop a.id actual a.after.ids demand pub out deck resident
    receipt.triples receipt.banks ((receipt.field 47 (by decide) (by decide)).trans tablePtr)
    ((receipt.field 71 (by decide) (by decide)).trans idPtr) frameRoom tableRoom tripleRoom _ outputRoom separate idRoom
  intro i
  exact bankRoom ((CubeVisits.teamList A.axis a.cube.header.blocks owner team).get i).1

/-- Both the task and private-call stages transport the actual raw gadget deck via the
address footprint. Private signs and choice bits have no shared-memory effects. -/
theorem wordPrepared_after_calls {P : CubePacket.Inputs a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s ℕ}
    {initial before : Memory w} (prepared : CubePacket.WordPrepared P a.id pub initial)
    (preparation : ∀ k,CubePacket.ReadAt P pub k → before k=initial k)
    {mac : TeamOpcode.Macros w 8} {s es t mt} (run : Runs pub mac callOwnedCells s before es t mt) :
    CubePacket.WordPrepared P a.id pub mt := by
  rw [CellDispatch.memory_after_owned_calls run]
  exact CubePacket.WordPrepared.transfer P prepared preparation

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalTallyGadgetHandoff.lean
section

/-! # Raw gadget IDs on the actual returned route and owned-row history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator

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

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9000 in
/-- From the original transmission and an actual owned return, recover the complete
raw gadget lookup precondition on the original team's output memory. The installed
words are the fixed position IDs chosen for this shortening identity. -/
theorem SharedWriters.returned_gadget_lookup (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) sa.cube.header.blocks sa.cube.K sa.cube.h decl group)
    (handoff : OwnedHandoff f g src sa.cube decl group template sa.id count F)
    {q : NativeAssignments.Routed (b := sa.cube.b) (s := sa.cube.s) owners}
    (receipt : ObservedOwned sa.cube decl group F owners (f.receivedRows g group) q)
    (u : Fin (R+1)) (demand : ℕ) :
    let data := bankData q.2 sa.cube.header.packetBase sa.cube.singleBank
    let numbering := Fin.valEmbedding ∘ owners q.1
    let amount := (CubeVisits.teamList data.axis sa.cube.header.blocks numbering u.val).length
    let lookup := SignedTaskArena.gadgetLookup sa (F.pub u) numbering u.val demand data
    LookupPointers (sa.lookupFrame amount) sa.after.ids (readings (F.pub u) 0) (src u) →
    sa.after.packed ≤ 2^w → amount ≤ sa.p.report.vertices →
    Tally.argumentWidth sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s ≤ sa.p.report.cubeWidth →
      CubePacket.WordPrepared lookup sa.id (F.pub u) (F.output u) := by
  intro data numbering amount lookup pointers fit capacity width
  let fr := sa.lookupFrame amount
  obtain ⟨deck,initial,tablePtr,idPtr⟩ := writer.owned_word_boot handoff u fr sa.after.ids rfl rfl rfl rfl pointers
  have read := writer.owned_readback symbols handoff receipt u
  have shape : decl=Assignment.Routed.trueDeclaration sa.cube.b sa.cube.s q.1 := receipt.observed.1.symm
  rw [shape] at read
  have cap := CubeAllocation.team_count sa.cube data.axis numbering u.val
  have primary : (F.pub u 0).val+112 ≤ sa.cube.header.header := handoff.pub u ▸ (handoff.room u).primary
  exact SignedTaskArena.wordPrepared_after_owned sa (F.pub u) numbering u.val demand data
    (F.input u) (F.output u) read deck initial tablePtr idPtr rfl cap capacity width primary fit

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedLookupRegions.lean
section

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Address regions of the genuine signed lookup after the owned schedule -/

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM FiniteEvaluator DiagonalTallyPacketEmit BorderVNP.Cube BorderVNP.Cube.Tally
open BorderVNP.Cube.Padding.Banks

variable {w : ℕ} (a : Layout) (pub : Arg → Word w) (owner : Fin a.cube.header.d → ℕ)
    (team demand : ℕ) (A : Data a.cube.n a.cube.header.d a.cube.header.blocks a.cube.b a.cube.h a.cube.K a.cube.s)

/-- Every read of the raw gadget ID computation, including its selected
packet-bank references, lies in one of the three actual signed-arena regions. -/
theorem gadgetLookup_readAt {addr : ℕ} (packet : A.packetBase=a.cube.header.packetBase)
    (read : CubePacket.ReadAt (gadgetLookup a pub owner team demand A) pub addr) :
    (∃ j ∈ CubePacket.frameWords, addr=(pub 0).val+j) ∨
    (a.cube.header.packetBase ≤ addr ∧ addr<a.cube.cellBank) ∨
    (a.cube.stop ≤ addr ∧ addr<CubeConstants.arenaEnd a.cube.stop a.id) := by
  let f := a.lookupFrame ((CubeVisits.teamList A.axis a.cube.header.blocks owner team).length)
  let scan := a.cube.scanner (pub 0).val team A.axis.val a.cube.rowSelectorBits
  have cap := CubeAllocation.team_count a.cube A.axis owner team
  exact CubeAllocation.read_location_numbered a.cube a.id a.id f a.after.ids rfl A packet cap
    (CubeTriple.visits (l:=scan) A owner) (fun i => ⟨((CubeVisits.teamList A.axis a.cube.header.blocks owner team).get i).1,rfl⟩)
    demand pub read

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorSignedLookupWriter.lean
section

/-! # Signed field lookup operands at the actual routing writer

The chosen joint reference spells the signed task arena's five field lookup
words and four fixed table pointers. The verified nine-stage public prefix
retains these low frame cells. The data compiler then writes the descriptor
rows and publishes their count, giving the pointer words on the actual input
of the shared writer and at the returned transmission.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally PackedHistoryCircuit
open LocalRow TeamContraction DiagonalTallyPacketEmit Transmission

variable {w width : ℕ} (task : SignedTaskArena.Layout) (old : Fin 81 → Word w)
variable (D : Packing.Directory.Layout) (origin edges cells raw team subtotal fresh profile gates outputs bits off ell : ℕ)
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {f : BroadcastFrame} {copy : List Bool}
variable {r t : Bank w} {m mt : Memory w} {es : List (TeamRAM.Event w)}
local notation "ext" => signedProfileExtension task old D origin edges cells raw team subtotal fresh profile gates outputs bits off ell
local notation "boot" => ExtendedFrame.installed m (Fin.val (pub 0)) (task.extension raw team subtotal old)
local notation "idBase" => CubeConstants.idBase task.cube.stop task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s

private theorem joint_operand (pins : BootPins pub f ext copy m)
    (j : ℕ) (field : j ∈ [45,71,80,83,84,47,79,81,82]) :
    readings m ((pub 0).val+j) = readings boot ((pub 0).val+j) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at field
  have fit : j-31 < 81 := by omega
  let i : Fin 81 := ⟨j-31,fit⟩
  have place : (pub 0).val+31+i.val=(pub 0).val+j := by dsimp [i]; omega
  have actual := (pins.extension i).trans (signedProfileExtension_lookupWord task old D origin edges cells raw team subtotal
    fresh profile gates outputs bits off ell i (by dsimp only [i]; simp only [List.mem_cons,List.not_mem_nil,or_false]; omega))
  exact congrArg Fin.val (place ▸ actual.trans (ExtendedFrame.installed_at m (pub 0).val _ i).symm)

variable (H : WriterHistory task.cube.n width pub mac r m es t mt)

/-- The primary frame words at the true shared writer entry equal those in the
original signed packet. The prefix certificate is checked on this history's
actual prefix, followed by its real data descriptor writer. -/
theorem WriterHistory.signed_lookup_fields (template : Frame) (visits : ℕ)
    (pins : BootPins pub f ext copy m) (room : task.after.packed ≤ 2^w)
    (primary : (pub 0).val+112 ≤ task.cube.header.header)
    (controls R : ℕ) (axis : Fin (task.cube.n+1)) (input : ℕ → ℕ) (P : (ℕ → ℕ) → Prop)
    {ticks : ℕ} {ok : Prop} (cert : TestRun pub mac (.block (beforeWriters task.cube.n width)) r m ticks ok
      (fun z => NativeEntry task.cube (pub 0).val controls axis R input (readings m) z.mem ∧ P z.mem))
    (ready : DataReady pub H.dataInput)
    (records : (DataWriter.layout (readings pub) (readings H.dataInput)).output=task.cube.records) :
    LookupPointers (task.lookupFrame visits) task.after.ids (pub 0).val (readings H.sharedInput) ∧
      CubeConstants.Fields (CubeConstants.inArena template task.cube.stop task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s)
        (pub 0).val idBase (readings H.sharedInput) := by
  have native := (cert.sound H.prefixRun).2.1
  have before (j : ℕ) (field : j ∈ [45,71,80,83,84,47,79,81,82]) :
      readings H.sharedInput ((pub 0).val+j)=readings boot ((pub 0).val+j) := by
    have bounds : j<112 ∧ j≠13 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at field
      omega
    have low := (Nat.add_lt_add_left bounds.1 (pub 0).val).trans_le primary
    have keep : H.sharedInput ((pub 0).val+j)=H.dataInput ((pub 0).val+j) := by
      rw [H.dataImage ready,DataWriter.publish,Function.update_of_ne (Nat.add_left_cancel.mt bounds.2),
        Packing.Directory.ISA.putWords_outside _ _ _ _ (Or.inl (records ▸ low.trans_le (secondary_le_records task.cube)))]
    exact (congrArg Fin.val keep).trans ((native.low _ low).trans
      (joint_operand task old D origin edges cells raw team subtotal fresh profile gates outputs bits off ell pins j field))
  have lookup := task.lookupPointers_at_boot visits (pub 0).val raw team subtotal m old room
  obtain ⟨zero,one,rec,ids⟩ := task.constantFields_at_boot template (pub 0).val raw team subtotal m old room
  refine ⟨lookup.transfer (fun j hj => before j ?_), (before 81 (by decide)).trans zero,(before 82 (by decide)).trans one,
    (before 79 (by decide)).trans rec,(before 47 (by decide)).trans ids⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj ⊢
  tauto

end RoutingISA.Evaluator

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube DiagonalTallyPacketEmit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext wire D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ}

/-- The shared writer and returned transmission retain the actual four signed
table pointers in the memory where the native installer starts. -/
theorem SharedWriters.returned_constant_fields (writer : SharedWriters f g src) (a : CubeArena.Layout)
    (frame count : ℕ) (tab : f.table = a.table frame count) (primary : frame+112 ≤ a.header.header)
    (fr : g.frame = frame) (template : Frame) (idBase : ℕ) (u : Fin (R+1))
    (fields : CubeConstants.Fields template frame idBase (src u)) :
    CubeConstants.Fields template frame idBase (readings (H u).history.val.2.2) := by
  have keep (j : ℕ) (lo : j<112) (diff : j≠13) := writer.returned_static a frame count tab u (frame+j)
    (((Nat.add_lt_add_left lo frame).trans_le primary).trans_le (Evaluator.secondary_le_records a))
    (by rw [fr]; exact Nat.add_left_cancel.mt diff)
  exact ⟨(keep 81 (by decide) (by decide)).trans fields.1,(keep 82 (by decide) (by decide)).trans fields.2.1,
    (keep 79 (by decide) (by decide)).trans fields.2.2.1,(keep 47 (by decide) (by decide)).trans fields.2.2.2⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubeRouteCompletedPreparation.lean
section

/-! # Joint route preparation from completed native schedules -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube BorderVNP.Cube.Physical PackedHistoryCircuit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
variable {frame : ℕ} {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
variable {startReg endReg : Fin (R+1) → Bank w} {initial final : Fin (R+1) → Memory w}
variable {log : Fin (R+1) → List (TeamRAM.Event w)} {dst ib hb sb : Fin (R+1) → ℕ}
variable {guess : Fin (R+1) → ℕ → Bool}
local notation "entries" => List.length (D.directory pp lp)
local notation "sharedLayout" => ar.sharedRows frame (Fin.val (Prod.fst decl)) (List.length (D.directory pp lp))
local notation "tab" => ar.table frame (List.length (D.directory pp lp)+ar.header.d.choose 2)
local notation "row" => RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h decl group
local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "PF" => fun u => G.processorFields u pin ext (ib u) (hb u) (sb u)
local notation "BF" => fun u => G.transferFrame u wire.header (dst u)

/-- The native pre-scheduler certificate and the actual source words required by both
directions of the transmission theorem. All writer-entry fields come from the recovered histories. -/
theorem SharedRoutePrepared.of_complete_schedules
    (H : ∀ u, WriterHistory ar.n (Tally.selectorWidth ar.n ar.K ar.h) (pub u) (mac u)
      (startReg u) (initial u) (log u) (endReg u) (final u))
    (done : ∀ u, ReturnedWriters ar D pp lp owner decl group ((PL) u) (H u))
    (teamCount : R+1 = ar.teams) (enough : 2 < ar.teams) (widths : wire.width = tableWidth tab row teamCount)
    (space : entries+ar.header.d.choose 2 ≤ ar.maxRows) (arenaFit : ar.stop < 2^w) (rowFit : (tab).RowsFit w row)
    (capacity : ∀ u x y, wire.header+legLoad enough ((tab).widthMatrix row) x y+
      legLoad enough ((tab).widthMatrix row) y x ≤ ((BF) u).capacity)
    (low : frame+112 ≤ ar.header.header) (base : ∀ u, (pub u 0).val = frame)
    (pointers : ∀ u, TablePointers tab (readings (initial u)))
    (sources : ∀ u, ProfileRouteInputs ((PF) u) ((BF) u) (pub u) (guess u) (initial u))
    (inputRoom : ∀ u, ((PF) u).header.length ≤ frame)
    (subRoom : ∀ u, frame+13 < ib u ∧ ib u+((PL) u).count ≤ ar.header.header)
    (frameFit : ∀ u, ((BF) u).Fits w (pub u 0).val)
    {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (id : I ↪ ℕ) (width : I → ℕ)
    (placement : Packing.Directory.BankPlacement D pp lp I cell id width) (bounds : D.DestinationBounds)
    (slabs : ∀ c, Packing.Directory.DataSlabs.size cell width c ≤ ar.cellStride)
    (processors : D.processors = r) (literal : D.literal = G.program.length+t) :
    SharedRoutePrepared G pin ext wire D pp lp owner ar.cellBank ar.cellStride tab row pub final dst ib hb sb guess ∧
      ∀ u, Runs (pub u) (mac u) (scheduleGroups ar.n (Tally.selectorWidth ar.n ar.K ar.h))
        (startReg u) (initial u) (log u) (endReg u) (final u) ∧
        (sharedLayout).Emitted (readings (H u).sharedInput) (readings (final u)) ∧
        (sharedLayout).Fits w (readings (H u).sharedInput) ∧
        SymbolFrame sharedLayout (readings (H u).sharedInput) ar.header.blocks ar.K ar.h decl group := by
  have atWriter (u : Fin (R+1)) :
      (sharedLayout).Fields (readings (H u).sharedInput) ∧ (sharedLayout).Fits w (readings (H u).sharedInput) ∧
      SymbolFrame sharedLayout (readings (H u).sharedInput) ar.header.blocks ar.K ar.h decl group := by
    have eqn := (H u).dataImage (done u).emission.demand.ready
    rw [eqn,← base u]
    exact ⟨(done u).emission.sharedFields,(done u).emission.sharedFit,(done u).emission.symbols⟩
  obtain ⟨ready,rs⟩ := SharedRoutePrepared.of_scheduled_writers H (fun u => (done u).emission.demand)
    teamCount enough widths space arenaFit rowFit capacity low base (fun u => (done u).low) pointers sources inputRoom subRoom
    frameFit (fun u => (atWriter u).1) (fun u => (atWriter u).2.1) (fun u => (atWriter u).2.2)
    (fun u => (done u).emission.pinLayout) cell id width placement bounds slabs processors literal
  exact ⟨ready,fun u => ⟨(rs u).1,(rs u).2,(atWriter u).2⟩⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end
