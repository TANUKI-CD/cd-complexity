-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalRoutedSourceReports
import Mathlib.Data.List.NodupEquivFin
import OAI.Computability.BorderVNP.DiagonalPinnedIssuedReportFrame
import OAI.Computability.BorderVNP.DiagonalRegisteredOwnerCoordinates
import OAI.Computability.BorderVNP.DiagonalSignedDictionaryRoom
import OAI.Computability.BorderVNP.DiagonalSignedCalibratedWriters
import OAI.Computability.BorderVNP.DiagonalSignedDemandPacket
import OAI.Computability.BorderVNP.DiagonalPublishedFrontWindows
import OAI.Computability.BorderVNP.DiagonalPositiveHeaderReturns
import OAI.Computability.BorderVNP.DiagonalSignedCorePacketOwners
import OAI.Computability.BorderVNP.PackedBottomRetainedBudget
import OAI.Computability.BorderVNP.RoutingISASignedReaderSources
import OAI.Computability.BorderVNP.DiagonalNativeTimedReaderSites
import OAI.Computability.BorderVNP.PackedRetainedSiteReportUse
import OAI.Computability.BorderVNP.DiagonalFrozenReportSiteRoom
import OAI.Computability.BorderVNP.CellPacketGeometryHistoryBus
import OAI.Computability.BorderVNP.PackedBottomSelectedReports
import OAI.Computability.BorderVNP.DiagonalRoutingHeaderOperands
import OAI.Computability.BorderVNP.DiagonalExternalFragmentLiveOrder
import OAI.Computability.BorderVNP.CubeScatterPaddingPublishedStages
import OAI.Computability.BorderVNP.CubeRouteCompletedPreparation

set_option Elab.async true

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalSourceReceivedRows.lean
section

/-! # Global cell order of the report rows fixed by a routed cube -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open Cube.Physical.NativeAssignments

variable {C T J : ℕ} (layout : Fin T → ReportLayout) (home : Fin J → Fin C)
    (payload : Fin J → ReportBundle) (team : Fin C → Fin T) (who : ℕ → ℕ)
    (assigned : ∀ c : Fin C,who c.val=(team c).val) (bank supply privateWidth : ℕ → ℕ)
    (digits : ∀ u : Fin T, ℕ → Fin (layout u).gadgets → Fin (layout u).countWidth → Bool)

private abbrev owned (u : Fin T) := (List.range C).filter fun c => decide (who c=u.val)

private def ownedMembership (u : Fin T) :
    {j : ℕ // j ∈ owned (C:=C) who u} ≃ {c : Fin C // team c=u} where
  toFun j := by
    have h := List.mem_filter.mp j.property
    let c : Fin C := ⟨j.val,List.mem_range.mp h.1⟩
    exact ⟨c,Fin.ext ((assigned c).symm.trans (of_decide_eq_true h.2))⟩
  invFun c := ⟨c.val.val,List.mem_filter.mpr ⟨List.mem_range.mpr c.val.isLt,
    decide_eq_true ((assigned c.val).trans (congrArg Fin.val c.property))⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

local notation3 (prettyPrint := false) "issued(" u ")" => sourceCells (layout u) home payload (Fin.val u) who bank supply privateWidth (digits u)

private noncomputable def sourceLocalOrder (u : Fin T) :
    Fin (issued(u)).length ≃ {c : Fin C // team c=u} :=
  (finCongr (List.length_map _)).trans ((List.Nodup.getEquiv (owned (C:=C) who u) (List.Nodup.filter _ List.nodup_range)).trans
    (ownedMembership team who assigned u))

/-- A fixed filtered report directory already indexes every cell exactly once,
in its selected owner's original ordinal order. The equivalence also covers
empty teams and cells containing zero bundles. -/
noncomputable def receivedSourceRows : ReceivedRows layout C where
  cells u := issued(u)
  order := (Equiv.sigmaCongrRight (sourceLocalOrder layout home payload team who assigned bank supply privateWidth digits)).trans
    (Equiv.sigmaFiberEquiv team)
  number u i := by
    change ((issued(u)).get i).number = (sourceLocalOrder layout home payload team who assigned bank supply privateWidth digits u i).val.val
    let f := sourceCell (layout u) home payload bank supply privateWidth (digits u)
    have bound : i.val < ((owned (C := C) who u).map f).length := i.isLt
    exact congrArg ReportCell.number (List.getElem_map f (l := owned (C := C) who u) (h := bound))

/-- The owner computed from the selected cube coordinates agrees with the
team indexing each of these globally numbered source rows. -/
theorem receivedSourceRows_owner (u : Fin T)
    (i : Fin ((receivedSourceRows layout home payload team who assigned bank supply privateWidth digits).cells u).length) :
    team ((receivedSourceRows layout home payload team who assigned bank supply privateWidth digits).order ⟨u,i⟩)=u :=
  (sourceLocalOrder layout home payload team who assigned bank supply privateWidth digits u i).property

end DiagonalTallyCellReports.ReportDirectory

namespace RoutingISA.Evaluator.SignedPrep

open Crossing CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments
open DiagonalTallyCellReports ReportDirectory

variable {D R bundles : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (ar : CubeArena.Layout) (N : Network D P bits) (cell : N.Site → Fin ar.cells)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (slot : LiveBit N cell ↪ Slot ar.n ar.header.d ar.header.blocks (ar.h*ar.b))
    (label : Fin ar.cells → Label (ar.n+1) ar.header.d)
    (charts : Fin (R+1) → ReportLayout) (home : Fin bundles → Fin ar.cells) (bodies : Fin bundles → ReportBundle)
    (supplied wires : ℕ → ℕ) (q : Routed (b := ar.b) (s := ar.s) owners)

/-- The seeded cube's report directory, before any private bank, per-cell
report or global subtotal is sampled. Its team rows are exactly those
decoded by the actual routed preparation equivalence. -/
noncomputable def routedReceivedRows : ReceivedRows charts ar.cells :=
  receivedSourceRows charts home bodies (fun c => owners q.1 (label c (chosen ar.b ar.s q.1)))
    (routedOwnerWord ar owners label q) (routedOwnerWord_at ar owners label q)
    (fun c => ar.cellBank+c*ar.cellStride) supplied wires (fun _ _ _ _ => false)

omit [Fintype P] in
theorem routedReceivedRows_cells (u : Fin (R+1)) :
    (routedReceivedRows ar owners label charts home bodies supplied wires q).cells u =
      (routedSourceReports ar N cell owners slot label charts home bodies supplied wires).cells q u := rfl

/-- Regroup the report returns over all actual teams on this routed selector
as the reports of these very same source cells. -/
def routedReportAssignments :
    (routedSourceReports ar N cell owners slot label charts home bodies supplied wires).actual q ≃
    ((u : Fin (R+1)) → ReportAssignments ((routedReceivedRows ar owners label charts home bodies supplied wires q).cells u)) :=
  Equiv.refl _

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalRoutedReportProposals.lean
section

/-! # The report proposal on a routed selection and all its receiving teams -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments
open DiagonalTallyCellReports ReportDirectory

/-- A routed source selection satisfying the endpoint tests, together with its
original report assignment on every team. -/
abbrev SourceReports.Proposals {R : ℕ} {ar : CubeArena.Layout}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    (source : SourceReports ar owners) :=
  (q : Subtype source.pins) × source.actual q.val

variable {D R bundles : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (ar : CubeArena.Layout) (N : Network D P bits) (cell : N.Site → Fin ar.cells)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (slot : LiveBit N cell ↪ Slot ar.n ar.header.d ar.header.blocks (ar.h*ar.b))
    (label : Fin ar.cells → Label (ar.n+1) ar.header.d)
    (charts : Fin (R+1) → ReportLayout) (home : Fin bundles → Fin ar.cells) (bodies : Fin bundles → ReportBundle)
    (supplied wires : ℕ → ℕ)

local_atom "dataRows" =>
  routedSourceReports ar N cell owners slot label charts home bodies supplied wires
local notation3 (prettyPrint := false) "received(" z ")" =>
  routedReceivedRows ar owners label charts home bodies supplied wires z
local_atom "pinned" =>
  {v : Routed (b:=ar.b) (s:=ar.s) owners // RoutedPins N cell owners slot v}
local_atom "ownerRows" =>
  (v : pinned) × ((u : Fin (R+1)) → ReportAssignments ((received(v.val)).cells u))

/-- The original pinned selection and its issued reports are exactly the same
selection with the received assignments on each team's own cell list. -/
def routedReportProposals : (dataRows).Proposals ≃ ownerRows := Equiv.refl _

omit [Fintype P] in
/-- Restoring a receiver's proposal gives the original layout, cells and
assignment at the chosen team. -/
theorem routedReportProposals_key (z : ownerRows) (u : Fin (R+1)) :
    let before := (routedReportProposals ar N cell owners slot label charts home bodies supplied wires).symm z
    (⟨_,_,before.2 u⟩ : (l : ReportLayout) × (cs : List (ReportCell l)) × ReportAssignments cs) =
      ⟨charts u,(received(z.1.val)).cells u,z.2 u⟩ := rfl

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalRoutedCallRows.lean
section

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Reading the routed source row through its actual global call ordinal -/

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM Crossing CellDispatch CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments
open DiagonalTallyCellReports ReportDirectory
open scoped Classical

variable {R J : ℕ} (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (label : Fin ar.cells → Label (ar.n+1) ar.header.d)
    (charts : Fin (R+1) → ReportLayout) (home : Fin J → Fin ar.cells) (bodies : Fin J → ReportBundle)
    (supplied wires : ℕ → ℕ) (q : Routed (b:=ar.b) (s:=ar.s) owners)
local_atom "routed" => routedReceivedRows ar owners label charts home bodies supplied wires q
local_atom "own" => fun c => owners q.1 (label c (chosen ar.b ar.s q.1))
local_atom "bank" => fun c => ar.cellBank+c*ar.cellStride

/-- All fields of an original routed cell are fixed by its actual global
ordinal, including its empty initial report digits and exact per-cell sidecars. -/
theorem routedReceivedRow (u : Fin (R+1)) (i : Fin ((routed).cells u).length) :
    ((routed).cells u).get i =
      sourceCell (charts u) home bodies bank supplied wires (fun _ _ _ => false) ((routed).order ⟨u,i⟩).val := by
  let old := ((routed).cells u).get i
  let src := sourceCell (charts u) home bodies bank supplied wires (fun _ _ _ => false)
  have mem := List.get_mem ((routed).cells u) i
  change old ∈ ((List.range ar.cells).filter fun c => decide (routedOwnerWord ar owners label q c=u.val)).map src at mem
  obtain ⟨n,_,e⟩ := List.mem_map.mp mem
  have key : n=((routed).order ⟨u,i⟩).val :=
    (congrArg ReportCell.number e).trans ((routed).number u i)
  exact e.symm.trans (congrArg src key)

/-- An actual post-builder owner table for the selected cube gives an occupied
dispatch entry for every source row of the native preparing equivalence. -/
theorem routedDispatch {w n : ℕ} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {gen : Fragment IO}
    (S : Fin (R+1) → PositiveTeam id gen n w) (p : ∀ u,(S u).Prefix) (calls : ℕ)
    (table : ∀ u, OwnerTable (S u).pub ((S u).postMemory (p u)) ⟨u.val,calls,ar.cells⟩ (PositiveTeam.ownerWord own))
    (u : Fin (R+1)) (i : Fin ((routed).cells u).length) :
    let c := (routed).order ⟨u,i⟩
    let f := Frame.ofMemory (S u).pub ((S u).postMemory (p u))
    c.val<f.count ∧ readings ((S u).postMemory (p u)) (f.address c.val)=f.team := by
  intro c f
  have owns := receivedSourceRows_owner charts home bodies own (routedOwnerWord ar owners label q)
    (routedOwnerWord_at ar owners label q) bank supplied wires (fun _ _ _ _ => false) u i
  have word := (table u).atRow c.val c.isLt
  rw [PositiveTeam.ownerWord,dite_eq_left c.isLt] at word
  have same : f=⟨u.val,calls,ar.cells⟩ := (table u).frame
  rw [same]
  exact ⟨c.isLt,word.trans (congrArg Fin.val owns)⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedReportRows.lean
section

/-! # The filled signed report directory on each history, before private claims -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open Packing.BundleDirectory

/-- A cell emitted by the stable original-bundle grouping contains exactly
its source bundles in ordinal order. -/
theorem sourceCells_bundles {C J : ℕ} (l : ReportLayout) (home : Fin J → Fin C)
    (payload : Fin J → ReportBundle) (team : ℕ) (who bank supply privateWidth : ℕ → ℕ)
    (digits : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (i : Fin (sourceCells l home payload team who bank supply privateWidth digits).length) :
    let r := (sourceCells l home payload team who bank supply privateWidth digits).get i
    r.bundles = (sourceRows home r.number).map payload := by
  intro r
  have hr : r ∈ sourceCells l home payload team who bank supply privateWidth digits := List.get_mem _ i
  obtain ⟨c,_,eq⟩ := List.mem_map.mp hr
  exact (congrArg (fun v : ReportCell l => v.bundles = (sourceRows home v.number).map payload) eq).mp rfl

/-- The reported widths on a compact cell come from that cell's global
supplied and private word counts. -/
theorem sourceCells_widths {C J : ℕ} (l : ReportLayout) (home : Fin J → Fin C)
    (payload : Fin J → ReportBundle) (team : ℕ) (who bank supply privateWidth : ℕ → ℕ)
    (digits : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (i : Fin (sourceCells l home payload team who bank supply privateWidth digits).length) :
    let r := (sourceCells l home payload team who bank supply privateWidth digits).get i
    r.supplied = supply r.number ∧ r.privateWires = privateWidth r.number := by
  intro r
  have hr : r ∈ sourceCells l home payload team who bank supply privateWidth digits := List.get_mem _ i
  obtain ⟨c,_,eq⟩ := List.mem_map.mp hr
  exact (congrArg (fun v : ReportCell l => v.supplied = supply v.number ∧ v.privateWires = privateWidth v.number) eq).mp ⟨rfl,rfl⟩

end DiagonalTallyCellReports.ReportDirectory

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
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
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

variable (parameters : RoutingISA.SignedTaskArena.Parameters)
local_atom "gap" => parameters.privateGap
local_atom "deliveries" => freeDirectory R r ((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))
  link tiles seedBlock ((fan S)^T*tiles) desc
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

variable (arenaBase profileBits : ℕ)
local_atom "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local_atom "task" => (SignedTaskArena.Layout.mk arena (cube.cubeID e) parameters)
variable (frame origin : Fin (R+1) → ℕ)
local_atom "charts" => fun u : Fin (R+1) =>
  reportLayout (task).before (task).after (frame u)
    (RoutingOutputs.controlsBase (origin u) (arena).cables cells (deliveries).entries ((R+1)*tiles))
    parameters.parameters parameters.siteWidth parameters.bodyCap (arena).stop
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

/-- The physical allocation's cable rectangle equals the selected program's
sparse old-edge and sewn-edge directory on this history. -/
theorem signedReportArena_cables : (arena).cables = (B).edgeRows := by
  change (boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1)) =
    (boundary S (d+1) T).edges+4*(R+1)*tiles
  rw [←seedPortCount (D:=D) d,Nat.mul_assoc]

/-- The actual physical report address map on each team. -/
noncomputable abbrev signedNativeReportLayouts : Fin (R+1) → ReportLayout := charts

/-- The chosen selector assigns each cell to its selected physical group owner. -/
noncomputable abbrev signedGroupOwner (v : Routed (b:=cube.b) (s:=cube.width) (B).owners)
    (c : Fin cells) : Fin (R+1) :=
  (B).owners v.1 ((packed).label c (BorderVNP.Cube.Physical.chosen cube.b cube.width v.1))

/-- The actual reduced receiving cell of each original serialized bundle. -/
noncomputable abbrev signedReportHome (j : Fin (deliveries).entries) : Fin cells := home j

/-- The original opaque factor packet, with the numeric absolute address of
its sidecar and the relative offset of its birth work in the receiving cell. -/
noncomputable abbrev signedReportBundle (j : Fin (deliveries).entries) : ReportBundle := bundle j

/-- Each actual history of the seed plan fits the report reservation of the chosen
signed task. The canonical private row numbering determines the original tile; its
word offset, birth offset and cell number are those of this history's deployed bank. -/
theorem signedReportBundle_frozen_room {extra exponent dlog Q A B₀ depthIndex : ℕ}
    {scale : EpochScales S (cube.pred+1) extra}
    (sched : JointSchedule.{0} scale (exponent+1) dlog Q A B₀ depthIndex)
    (initial : TeamContraction.ProcessorSlots.StartupArena) (H reserve ceiling outputs field : ℕ)
    (dirs : SignedTaskArena.GeometryDirectories)
    (length : r=stretch sched.ρ (k+1))
    (chart : CoverScale.initialDepth (Cube D) r (k+1)=d+1)
    (history : T=epochs scale.τ (k+1)) (team : R=sched.physical.teamsPred (k+1)) :
    let sa := sched.frozenSignedTask cube (k+1) k s H initial deliveries reserve ceiling outputs field dirs
    (∀ c : Fin cells, supplementWords ((BundleDirectory.sourceRows home c.val).map bundle) ≤ sa.p.report.supplementStride) ∧
    (∀ j, (bundle j).positions.length ≤ sa.p.report.marked) ∧
    (∑ j, (bundle j).useCount) = sa.p.report.uses := by
  let orig := (bundleIdx).trans (Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2)))
  exact sched.frozenReportBundle_room cube (copies:=copies) W position orig code sites edges ports ch gp
    sourceSlot boxStart (fun _ _ => false) initial deliveries H reserve ceiling outputs field dirs length chart
    (by rw [history]; rfl) (count.trans (congrArg (·+1) team)) home

/-- The birth checker and report sidecar share one original row address,
source order, copy count, work range and native finite factor list. -/
noncomputable abbrev signedReportCoreBundles (j : Fin (deliveries).entries) : Packing.BottomReports.Bundle :=
  W.seedCoreBundle position code sites edges ports ((bundleIdx j).2) (sourceSlot j) (boxStart j) copies

/-- Opaque stored one-copy factor body of the original physical packet. -/
noncomputable abbrev signedReportBody (j : Fin (deliveries).entries) : List CellSparse.Factor :=
  W.seedStored position code sites edges ports ch gp (bundleIdx j).2

/-- The complete retained bundle list of a cell, in native original source order. -/
noncomputable abbrev signedCellBundles (c : Fin cells) : List Packing.BottomReports.Bundle :=
  (Packing.BundleDirectory.sourceRows home c.val).map
    (fun j => W.seedCoreBundle position code sites edges ports (bundleIdx j).2 (sourceSlot j) (boxStart j) copies)

/-- Every original physical bundle has a positive copy count and a nonempty
work stride, including a tile with no selected private source wires. -/
theorem signedReportOrigins_positive (hr : 0<r) (j : Fin (deliveries).entries) :
    0 < (bundle j).header.copies ∧ 0 < (bundle j).header.stride := by
  have copiesPos : 0 < copies := Nat.pos_of_ne_zero (fun h => by rw [h,Nat.mul_zero] at count; omega)
  have capPos := seedSiteCapacity_pos (Nat.succ_pos k) hr axes d
  change 0<copies ∧ 0<_ + seedSiteCapacity (k+1) r axes d
  exact ⟨copiesPos,Nat.add_pos_right _ capPos⟩

/-- All named source rows are genuine retained births of the terminal checker,
with the same physical private work base and sparse site number. -/
theorem signedReportRetainedBirths :
    RetainedBirths net (fun v => ((B).cell v).val) (fun v => ((B).programs v).program) (B).siteID original
      (fun j => W.seedCoreBundle position code sites edges ports (bundleIdx j).2 (sourceSlot j) (boxStart j) copies) := by
  let ix := ((bundleIdx).trans (Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2)))).toEmbedding
  apply signedSewn_retainedBirths W position code sites edges ports table C words good seeds key (num ∘ pos)
    G₁ count hp rfl q ix (fun v => ((B).cell v).val) (B).siteID sourceSlot boxStart
  intro j
  exact (FiniteEvaluator.Merged.CellKey.site net (B).cell Fin.valEmbedding (home j) (B).siteID
    (fun v => ((B).programs v).program) ⟨original j,rfl⟩).symm

/-- Every original report body is read at the retained vertex of its
original row-major bundle. Its source slot includes the reserved report gap. -/
noncomputable def signedReportSources : SourceReports arena (B).owners :=
  routedSourceReports arena net (B).cell (B).owners (B).slot (packed).label charts home bundle supply wire

local_atom "sources" => plan.signedReportSources p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin

/-- The physical padding condition in the selected report source is the
same pair of endpoint tests that defines a reconstructed routed cube. -/
theorem signedReportSources_route :
    {v : Routed (b:=cube.b) (s:=cube.width) (B).owners // (sources).pins v} = (B).Route cube.width := rfl

/-- On a raw routed choice the report-source admission is exactly the
native pair of endpoint padding tests, before a report or cell bank is fixed. -/
theorem signedReportSources_pins (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) :
    (sources).pins v ↔ RoutedPins net (B).cell (B).owners (B).slot v := Iff.rfl

/-- Actual globally numbered signed report rows at the chosen selector. -/
noncomputable def signedReceivedRows (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) :
    ReceivedRows charts (B).cells :=
  routedReceivedRows arena (B).owners (packed).label charts home bundle supply wire v

local_atom "received" => plan.signedReceivedRows p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin

/-- The reports sampled from the selected routed source index exactly
those same true cells, including empty cells and empty choices. -/
def signedReportAssignments (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) :
    (sources).actual v ≃ ((u : Fin (R+1)) → ReportAssignments ((received v).cells u)) := Equiv.refl _

/-- The global numerical row on every issued team-local cell, including
cells with no opaque originals. -/
theorem signedReceivedRows_number (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (u : Fin (R+1))
    (i : Fin ((received v).cells u).length) :
    (((received v).cells u).get i).number = ((received v).order ⟨u,i⟩).val := (received v).number u i

/-- The joined team's two source widths are the actual supplied lanes and
the actual private wire and program sizes at its retained global cell. -/
theorem signedReceivedRows_widths (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (u : Fin (R+1))
    (i : Fin ((received v).cells u).length) :
    let c := ((received v).order ⟨u,i⟩).val
    let row := ((received v).cells u).get i
    row.supplied = supply c ∧ row.privateWires = wire c := by
  intro c row
  have sz := sourceCells_widths (charts u) home bundle u.val (routedOwnerWord arena (B).owners (packed).label v)
    (fun c => (arena).cellBank+c*(arena).cellStride) supply wire (fun _ _ _ => false) i
  have eq : row.number = c := (received v).number u i
  exact ⟨sz.1.trans (congrArg supply eq),sz.2.trans (congrArg wire eq)⟩

/-- A cell's opaque sources occur in increasing original bundle ordinal. -/
theorem signedReceivedRows_bundles (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (u : Fin (R+1))
    (i : Fin ((received v).cells u).length) :
    (((received v).cells u).get i).bundles =
      (Packing.BundleDirectory.sourceRows home ((received v).order ⟨u,i⟩).val).map bundle := by
  rw [←(received v).number u i]
  exact sourceCells_bundles (charts u) home bundle u.val (routedOwnerWord arena (B).owners (packed).label v)
    (fun c => (arena).cellBank+c*(arena).cellStride) supply wire (fun _ _ _ => false) i

/-- The selected report source and the retained private checker count the
same marked-use digits on every team-local cell. -/
theorem signedReceivedRows_useCount (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (u : Fin (R+1))
    (i : Fin ((received v).cells u).length) :
    ((((received v).cells u).get i).bundles.map ReportBundle.useCount).sum =
      (((Packing.BundleDirectory.sourceRows home ((received v).order ⟨u,i⟩).val).map
        (fun j => W.seedCoreBundle position code sites edges ports (bundleIdx j).2 (sourceSlot j) (boxStart j) copies)).map
          Packing.BottomReports.Bundle.useBits).sum := by
  rw [plan.signedReceivedRows_bundles p fit W position code sites edges ports table words good seeds free count pos
    num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v u i]
  simp only [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  exact W.seedUseBundle_useBits position code sites edges ports ch gp (bundleIdx j).2 (sourceSlot j)
    (boxStart j) copies (fun _ => false)

/-- Ownership of each returned local cell in the numbered global directory. -/
theorem signedReceivedRows_owner (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (u : Fin (R+1))
    (i : Fin ((received v).cells u).length) :
    (B).owners v.1 ((packed).label ((received v).order ⟨u,i⟩) (BorderVNP.Cube.Physical.chosen cube.b cube.width v.1)) = u :=
  receivedSourceRows_owner _ _ _ _ _ _ _ _ _ _ u i

/-- Readback of each original's public origin in exactly the order of the
physical description pairs. -/
theorem signedReportSources_original (j : Fin (deliveries).entries) :
    original j = (enrichedOuterHosts M leaf q).site (bundleIdx j) := rfl

/-- Common reference bank of this attained signed history, in the same
cell and native port order as its report and packet sources. -/
noncomputable def signedReportReferenceBank :=
  RoutingOutputs.NativeDemands.referenceBank net cell edge port deliveries original live gap (fun _ => rfl)

/-- The original private row is in its actual report cell, and the report
reads its opaque body from that cell's bank at the reference displacement. -/
theorem signedReportBundle_referenceSlot (j : Fin (deliveries).entries) :
    let row := (deliveries).keyPlacement
      (RoutingOutputs.NativeDemands.privatePair net cell edge port deliveries original live gap)
      (RoutingOutputs.NativeDemands.livePair net cell edge port deliveries original live gap) (.inl j)
    row.1=(home j).val ∧
      (bundle j).header.siteSlot=(arena).cellBank+row.1*(arena).cellStride+row.2 := by
  intro row
  have placed := RoutingOutputs.NativeDemands.keyPair net cell edge port deliveries original live gap (.inl j)
  have own : row.1=(home j).val := congrArg Prod.fst placed
  have disp : row.2=(RoutingOutputs.NativeDemands.destination net cell edge port deliveries original live gap (.inl j)).2 :=
    congrArg Prod.snd placed
  exact ⟨own,congrArg₂ (fun c z => (arena).cellBank+c*(arena).cellStride+z) own.symm disp.symm⟩

/-- On an actual native placement the absolute opaque pointer, local work base and
four geometry fields are precisely those of the selected signed report source. -/
theorem signedReportBundle_geometryHeader {levels ownerWidth word machineWord : ℕ} {σ : Type} [Fintype σ]
    (fields : Packing.CellAddressCircuit.Fields (B).siteRows (B).edgeRows (B).portRows cells levels ownerWidth word σ)
    (x : σ → Bool) (u : Fin (R+1)) (before placed after : ℕ → ℕ)
    (physical : Packing.CellAddressPhysical.Represents net cell charges (B).siteID edge port fields x)
    (ids : ∀ c, (fields.cells c).val=c.val)
    (room : ∀ c, guessedSize net cell c+siteSize net cell c charges+suppliedSize net cell c<2^word)
    (route : RoutingOutputs.Image fields ((B).siteID ∘ original) (port ∘ live ∘ finProdFinEquiv.symm) x (origin u) before)
    (placedRows : (RoutingOutputs.privateLayout (frame u) (origin u) (B).edgeRows cells (deliveries).entries desc gap).Image
      before (deliveries).entries placed)
    (placementRoom : (RoutingOutputs.privateLayout (frame u) (origin u) (B).edgeRows cells (deliveries).entries desc gap).Fits
      machineWord before)
    (kept : ∀ j : Fin (deliveries).entries, let raw := (RoutingOutputs.bases (origin u) (B).edgeRows cells (deliveries).entries).privatePairs
      after (raw+2*j.val)=placed (raw+2*j.val) ∧ after (raw+2*j.val+1)=placed (raw+2*j.val+1))
    (hostWord : ∀ c : Fin cells, after ((arena).hostDirectory+2*c.val+1)=(arena).cellBank+c.val*(arena).cellStride)
    (j : Fin (deliveries).entries) :
    let sh := W.frozenBundleShapes position ((fan S)^T) copies j
    let l := RoutingOutputs.privateLayout (frame u) (origin u) (B).edgeRows cells (deliveries).entries desc gap
    geometryHeader (Retains.id net) (B).siteID fields (x:=x) l after (arena).hostDirectory original j
      sh.copies sh.fine sh.incoming sh.cap = (bundle j).header := by
  exact RoutingOutputs.NativeDemands.placed_bundle_header net cell charges (B).siteID edge port deliveries original live gap
    fields x physical ids room (frame u) (origin u) (arena).hostDirectory (arena).cellBank (arena).cellStride machineWord
    before placed after (W.frozenBundleShapes position ((fan S)^T) copies) (fun _ => rfl)
    route placedRows placementRoom kept hostWord j

/-- The opaque factor body and the sidecar positions read by the report
routine are exactly the ones in this original witness's transmitted description. -/
theorem signedReportBundle_sourcePayload (j : Fin (deliveries).entries) :
    (bundle j).factors=W.seedStored position code sites edges ports ch gp (order (finProdFinEquiv.symm j).2) ∧
    (bundle j).positions=W.seedPositions position code sites edges ports (order (finProdFinEquiv.symm j).2) := ⟨rfl,rfl⟩

/-- The declared minimum and cube capacity tested on this history's true
native receivers and original field widths, including zero-width entries. -/
def signedBroadcastAllowed (raw : RawBroadcast arena) : Prop :=
  broadcastAllowed R (TeamScales.exterior ξ r (k+1)) (packed).blocks cube.b cube.copies cube.h
    (packed).label recv weight raw

/-- Every routed assignment reconstructed on the selected signed directory
broadcasts an admissible header on the actual profile's calibrated row list. -/
theorem signedBroadcastAllowed_honest (admitted : plan.AdmitsSignedPackets cube α ξ count calibrated)
    (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) :
    broadcastAllowed R (TeamScales.exterior ξ r (k+1)) (packed).blocks cube.b cube.copies cube.h
      (packed).label recv weight (routeBroadcast arena (B).owners v).val := by
  exact admitted G₀ lit order position W code sites edges ports table words good hd hp q number gap v.1

/-- Width of the routing-table census installed by the signed owner scanner.
The data part is the native private and live demand list on this history.
Every unordered pair of distinct labels contributes one further slot. -/
noncomputable def signedNativeReportEntries : ℕ :=
  (demandRows).length+(BorderVNP.Cube.alphabet α (k+1)).choose 2

local_atom "teamReportProposals" =>
  (v : (B).Route cube.width) × ((u : Fin (R+1)) → ReportAssignments ((received v.val).cells u))

/-- Reading the pinned route and the report from the chosen history gives the
original selection together with its actual ordered reports at every team. -/
noncomputable def signedPinnedReportProposals : (sources).Proposals ≃ teamReportProposals := by
  dsimp only [signedReportSources,signedReceivedRows,CoreDirectory.Route]
  exact routedReportProposals arena net (B).cell (B).owners (B).slot (packed).label charts home bundle supply wire

local_atom "reportProposals" => plan.signedPinnedReportProposals p fit W position code sites edges ports
  table words good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin

/-- The inverse at a receiving team preserves the entire layout, cell list
and report assignment on that history. -/
theorem signedPinnedReportProposals_key (z : teamReportProposals) (u : Fin (R+1)) :
    let before := (reportProposals).symm z
    (⟨_,_,before.2 u⟩ : (l : ReportLayout) × (cs : List (ReportCell l)) × ReportAssignments cs) =
      ⟨_,_,z.2 u⟩ := by
  dsimp only [signedPinnedReportProposals]
  exact routedReportProposals_key arena net (B).cell (B).owners (B).slot (packed).label charts home bundle supply wire z u

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedReportMarkRoom.lean
section

/-! # Physical word and shift bounds for the marked slots of selected signed reports -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar TeamScales
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p)

/-- Decoding a marked position identifies its original grammar label and a bit of
a bounded exponent. In particular the decoded place is a valid machine shift. -/
theorem sidecarPositions_markRoom (c : Fin q → Deck (depth+2)) (next : ℕ) {w : ℕ}
    (labels : ∀ a, code a < 2^w) (hr : 1 ≤ r) (width : logWidth r n ≤ w) :
    ∀ x ∈ W.sidecarPositions position code siteID edgeID portID c next, x.parameter < 2^w ∧ x.place < w := by
  intro x mem
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
  let a := W.sidecarEquiv position code siteID edgeID portID c next i
  have fields := W.sidecarEquiv_fields position code siteID edgeID portID c next i
  have bits : Nat.clog 2 (r*(2*d.val+1)+1) ≤ logWidth r n := by
    rw [Shortening.PublicCapacity.public_logWidth]
    apply Nat.clog_mono_right
    have h : 2*d.val+2 ≤ 2*n := by have := d.isLt; omega
    nlinarith [Nat.mul_le_mul_left r h]
  exact ⟨fields.1.trans_lt (labels a.val.1),fields.2.1.trans_lt (a.val.2.isLt.trans_le (bits.trans width))⟩

end Packing.DeckGrid.WiredWitness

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
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)

variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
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
variable (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (arenaBase profileBits : ℕ) (frame origin : Fin (R+1) → ℕ)
local_atom "code" => (ParseTable.numberedLabelEquiv ord k s).toEmbedding.trans Fin.valEmbedding
local_atom "B" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters.privateGap
local_atom "rc" => plan.signedReceivedRows p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin

/-- Every mark of every cell received by a selected team fits the physical word.
The parameter and shift bounds are uniform over all routes and all teams. -/
theorem signedReceivedRows_markRoom {w : ℕ} (labels : Branch.pairedTableParameters (k+1) s ≤ 2^w)
    (hr : 1 ≤ r) (width : logWidth r (k+1) ≤ w)
    (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (u : Fin (R+1)) :
    ∀ c ∈ (rc v).cells u, ∀ b ∈ c.bundles, ∀ x ∈ b.positions, x.parameter < 2^w ∧ x.place < w := by
  intro c hc b hb x hx
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hc
  rw [plan.signedReceivedRows_bundles p fit W position code sites edges ports table words
    good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v u i] at hb
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
  exact W.sidecarPositions_markRoom position code sites edges ports _ _
    (fun a => (ParseTable.numberedLabelEquiv ord k s a).isLt.trans_le labels) hr width x hx

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

namespace Diagonal

open Filter Crossing Branch TeamScales PackedHistoryCircuit.Normalized

universe u
variable {F : Type*} [Field F] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {a extra E d Q A B j : ℕ} {s : EpochScales S a extra}

/-- The selected marked reports all fit the word on this same large-length
range, before choosing any of their potential routed cells. -/
theorem JointSchedule.eventually_markRoom (b : JointSchedule.{u} s (E+1) d Q A B j) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let w := b.physical.word n
      pairedTableParameters n (stretch b.σ n) ≤ 2^w ∧ 1 ≤ r ∧ logWidth r n ≤ w :=
  b.eventually_gridMarkWidths

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedReceivedBounds.lean
section

/-! # The true fixed signed compiler at each physically received report row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.ExternalSew
open TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter Boundary GridHosts
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r t pins link inner n g d copies T w : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {key : Fin g}
    {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (pos : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order pos copies).Tables K)
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ d+1}
    (C : Compiled (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) =>
      copies*inputBlockWidth r n (Fintype.card (Cube D)) d) deep budget cap w)
    (words : Pins S (d+1) (boundary S (d+1)) w 0 → Bool)
    (good : Good budget 0 (seedState S G d order pos copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    {nc : ℕ} (ids : Fin (tileCount (Fintype.card (Cube D)) d) ↪ Fin nc)
    (number : e.Entry → ℕ)
    (real : Wiring R r t pins link inner n Edge)
    (count : (fan S)^T*copies = R+1)
    (hp : (fieldSewParams real (Fintype.card (Cube D)) d).Valid)
local_atom "axes" => Fintype.card (Cube D)
local_atom "adm" => Good (S := S) (start := d+1) (P := Fin (tileCount axes d))
  (bits := fun _ => copies*inputBlockWidth r n axes d) (shape := boundary S (d+1)) (w := w) budget
local_atom "leaf" => (Subtype.mk (seedState S G d order pos copies table words) good : Admissible adm 0)
local_atom "src" => wiredSeedStatePrograms S W pos tag sites edges ports copies table words
local_atom "dir" => C.privateSiteRows ids seeds
local_atom "lastPorts" => Flat.portRows T (privatePorts S ids T)

variable (placed : (seedState S G d order pos copies table words).pack.layout =
      (wiredGrid real (Fintype.card (Cube D)) d order pos).groupedRepeat
        (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) => inputBlockWidth r n (Fintype.card (Cube D)) d) order copies)

open InheritedBank

open BottomReports DiagonalTallyCellReports CellSparse BorderVNP.Cube.Physical.NativeAssignments

set_option maxHeartbeats 3200000 in
/-- On a genuine selected public history the complete private compiler supplies
all the local load, scalar, table, guard and range obligations of each physical
report. The inputs identify just its actual packet layout and original bundle
inventory. None depend on the report bits or on an acceptance assumption. -/
theorem signedSewn_receivedBounds (hm : 0 < m) (dB : ℕ)
    (q : (packHistory (Subtype.mk (seedState S G d order pos copies table words) good) C.machine.epoch T).Index)
    {cells teams : ℕ} (code : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)
    (short : inputBlockWidth r n axes d ≤ link) {M ext width gadgets limit : ℕ}
    (gp : 0 < gadgets) (fits : ∀ z, number z ≤ gadgets-1) {J : Type} [Fintype J]
    {lay : Fin teams → ReportLayout} (Rcv : ReceivedRows lay cells)
    (bundle : J → Bundle) (origins : Fin cells → List J) :
    let degree := Fintype.card (Direction axes)
    let K₀ := seedBoxCapacity n r axes d degree
    let mass := baseMass degree K₀ (seedChannelWidth n r axes d) copies dB
    let length := S.publicProgramFactor^T*mass
    let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    let Z := signedMarkedLimit copies K₀ coeff length
    let st := ((packHistory leaf C.machine.epoch T).term q).val
    let cell := fun v => code (reduceMove (depth S (d+1) T) (st.route.origin v))
    let N := enrichedSewnLayout real axes d order pos count C.machine leaf placed q
    let pr := enrichedSewnPrograms real axes d order pos count C.machine leaf placed lastPorts hp q
      (C.machine.terminalPrivatePrograms dir number leaf src q)
    SignedReceivedScale M ext width gadgets length (max (tableLimit e) (max 8 K₀)) Z limit →
    ∀ {slots : ℕ} (site : N.Site ↪ Fin slots) (owner : Fin slots → ℕ) (host : J ↪ N.Site),
    (∀ v, owner (site v)=(cell v).val) →
    (∀ t, (lay t).gadgets=gadgets ∧ (lay t).countWidth=width) →
    RetainedBirths N (fun v => (cell v).val) (fun v => (pr v).program) site host bundle →
    (∀ c,(origins c).Nodup) → (∀ c j,j ∈ origins c → (cell (host j)).val=c.val) →
    (∀ c j, j ∈ origins c → 0<(bundle j).header.copies ∧ 0<(bundle j).header.stride) →
    (∀ u i,(((Rcv.cells u).get i).bundles.map ReportBundle.useCount).sum=
      (((origins (Rcv.order ⟨u,i⟩)).map bundle).map Bundle.useBits).sum) →
      ReceivedBounds Rcv N cell site owner pr host bundle origins M ext Z (gadgets-1) (tableLimit e) (16*(e.count+1)) limit := by
  intro degree K₀ mass length coeff Z st cell N pr scale slots site owner host owned layout retained unique belongs copiesPos uses
  have numeric := signedSewn_sourceNumbers W pos tag sites edges ports table C words good seeds ids number real count hp placed
    hm dB q code short
  have structural := signedSewn_wellFormed W pos tag sites edges ports table C words good seeds ids number real count hp placed q
  have compiler := signedSewn_compilerFields W pos tag sites edges ports table C words good seeds ids number real count hp placed
    (gadgets-1) fits q
  have charge (c : Fin cells) (ex : Bool) :
      localRecords N ex pr.fullFields.prior pr.fullFields.payload (fun v => (cell v).val=c.val) ≤ M := by
    simpa only [Fin.val_inj] using (numeric.1 c ex).trans scale.program
  refine ⟨owned,fun v => (pr v).size,fun v => (structural v).2.1,
    fun v => (pr v).retention.locality (structural v).1,fun v => (structural v).2.2.1,fun v => (structural v).2.2.2,
    fun c => charge c false,fun c => charge c true,fun t => (layout t).1 ▸ scale.gadgetsFit,
    fun t => (layout t).2 ▸ scale.wordFit.trans (Nat.le_succ _),fun t => (layout t).2 ▸ scale.digits,
    fun t => (layout t).2 ▸ scale.digitFit,?_,numeric.2,fun v => (compiler v).1.2.1,
    fun v => (compiler v).1.2.2,?_,?_,retained,unique,belongs,copiesPos,uses⟩
  · intro t; rw [(layout t).1,(layout t).2]; exact scale.space
  · intro v fs hf f h
    obtain ⟨low,high⟩ := (compiler v).2 fs hf f h
    exact ⟨low.mono scale.relative,high⟩
  · intro t i v _ fs hf f h
    rw [(layout t).1]
    exact ((compiler v).2 fs hf f h).2.range gp

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedSignedTerms.lean
section

/-! # Equation (11.2) on the same chart-specific terms decoded by the signed processor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments BorderVNP.Cube
open Branch ResidueBox ResidueIndex ResiduePins
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K F : Type} [Field K] [Field F] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pin link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work) (cube : FixedCube F) (φ : F →+* K)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) {qchar : ℕ}
    {common : CommonField e (φ ∘ cube.table) qchar k s ord} (chart : AdvisedBranch common)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local_atom "pins" => (pairedTableParameters (k+1) s+2)*pin
local_atom "scalarIDs" => e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width
local_atom "code" => (ParseTable.numberedLabelEquiv ord k s).toEmbedding.trans Fin.valEmbedding
local_atom "num" => (Fintype.equivFin (scalarIDs)).toEmbedding.trans Fin.valEmbedding
local_atom "axes" => Fintype.card (Cube D)
local_atom "tiles" => GridHosts.tileCount axes d
local_atom "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d order position copies).Tables K)
local_atom "M" => plan.compiled.machine
local_atom "mass" => initialMass (D:=D) (k+1) r d copies header
local_atom "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := 60*logWidth r (k+1)) (boundaryBudget S mass)
variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
local_atom "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local_atom "G₁" => SewnTape.wiring p fit free pins
local_atom "Y" => chart.gadgets ∘ Sum.inl
local_atom "Hist" => (packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).Index
variable (hp : (fieldSewParams (SewnTape.wiring p fit free ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d).Valid)
    (α ξ : ℝ) (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells) (gap : ℕ)

/-- The source indexes a tuple of independent original copies under each outer history. -/
noncomputable local instance selectedBatchFinite {fan copies T : ℕ} : Fintype (Port fan (Fin copies × Unit) T) :=
  Replay.batchFinite fan (Fin copies × Unit) T

local_atom "packets" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap
local_atom "banks" => canonicalBank (G := G₁) hp.block (GridHosts.gridRoom G₁ Fintype.card_pos)
local_atom "tags" => EnrichedTape.tags (Gadget := scalarIDs) p fit W position free count M leaf rfl
  Y chart.preserves_paid Sum.inl hp.block
local_atom "dir" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count Sum.inl num hp
local_atom "rawWidth" => Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool
local_atom "put" => (Sum.inr : TableEntry cube.pred cube.b cube.h cube.copies cube.width → scalarIDs)

/-- A single term in the selected row and history. Its original witnesses,
public packet, substituted free lanes and table-entry coordinates are those
of the one compiler installation used by the physical evaluator. -/
noncomputable abbrev selectedSignedTerms (raw : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) (q : Hist) : Type :=
  Σ z : Fin ((fan S)^T) → Fin copies → W.Hidden position, (packets q).Passing (tags q z) (banks raw) put

local_atom "Term" => selectedSignedTerms plan cube φ ord chart p fit W position sites edges ports table
  words good free count hp α ξ calibrated lit hd number gap

/-- Each selected history has a genuine finite set of passing assignments on its actual packet. -/
@[instance_reducible] noncomputable def selectedSignedTermFinite (raw : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) (q : Hist) :
    Fintype (Term raw q) := by
  letI (z : Fin ((fan S)^T) → Fin copies → W.Hidden position) :
      Fintype ((packets q).Passing (tags q z) (banks raw) put) := (packets q).passingFintype (tags q z) (banks raw) put
  unfold selectedSignedTerms
  infer_instance

/-- Decode on the selected chart with the canonical raw substitution and the
same integer coordinate for each paid or cube scalar, including a zero entry. -/
noncomputable def selectedSignedDecode (raw : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) (q : Hist) :
    let B := dir q cube α ξ calibrated lit hd number gap
    {v : B.Route cube.width × B.Bank // B.Guard (banks raw) v} ≃ Term raw q :=
  signedPinnedPaths plan p fit W position code sites edges ports table words good seeds free count Y chart.preserves_paid
    Sum.inl num hp q cube α ξ calibrated lit hd number gap put (banks raw)

/-- The tally is the original numbered coefficient in the row expansion,
including every selected scalar occurrence and every parameter power. -/
noncomputable def selectedSignedAssigned (raw : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool)
    (path : Σ q : Hist, Term raw q) :=
  EnrichedTape.assigned (Gadget := scalarIDs) p fit W position free count M leaf rfl Y chart.preserves_paid
    Sum.inl hp.block packets put banks ord raw path

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedRunAsEnriched.lean
section

/-! # Complete selected executions on the path type of the original row expansion -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments BorderVNP.Cube
open Branch ResidueBox ResidueIndex ResiduePins
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K F : Type} [Field K] [Field F] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pin link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work) (cube : FixedCube F) (φ : F →+* K)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) {qchar : ℕ}
    {common : CommonField e (φ ∘ cube.table) qchar k s ord} (chart : AdvisedBranch common)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local_atom "pins" => (pairedTableParameters (k+1) s+2)*pin
local_atom "scalarIDs" => e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width
local_atom "code" => (ParseTable.numberedLabelEquiv ord k s).toEmbedding.trans Fin.valEmbedding
local_atom "axes" => Fintype.card (Cube D)
local_atom "tiles" => GridHosts.tileCount axes d
local_atom "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d order position copies).Tables K)
local_atom "M" => plan.compiled.machine
local_atom "mass" => initialMass (D:=D) (k+1) r d copies header
local_atom "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := 60*logWidth r (k+1)) (boundaryBudget S mass)
variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) d order position copies table words))
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
local_atom "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local_atom "G₁" => SewnTape.wiring p fit free pins
local_atom "Y" => chart.gadgets ∘ Sum.inl
local_atom "Hist" => (packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).Index
variable (hp : (fieldSewParams (SewnTape.wiring p fit free ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d).Valid)
    (α ξ : ℝ) (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells) (gap : ℕ)

/-- The source indexes a tuple of independent original copies under each outer history. -/
noncomputable local instance selectedTransportTeams {fan copies T : ℕ} : Fintype (Port fan (Fin copies × Unit) T) :=
  Replay.batchFinite fan (Fin copies × Unit) T

local_atom "packets" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap
local_atom "banks" => canonicalBank (G := G₁) hp.block (GridHosts.gridRoom G₁ Fintype.card_pos)
local_atom "rawWidth" => Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool
local_atom "put" => (Sum.inr : TableEntry cube.pred cube.b cube.h cube.copies cube.width → scalarIDs)

open TeamContraction.ProcessorSlots RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine VPVNP.BurstRAM

attribute [local irreducible] Nat.clog UniversalMachine.programPrefix

variable [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    {mult tally : ℕ} (reader : ChosenReader chart (R+1) r mult tally rw pin)
    (args : Fin (R+1) → UnitAddresses) (mac : TeamOpcode.Macros rw 8)
    (pub : Fin (R+1) → Arg → Word rw) (reg : Fin (R+1) → Bank rw)
    (limit burst : ℕ)
    (j : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (k+1) s))
      (chart.pinRadius (R+1) r))

local_atom "selectedPath" =>
  fun i : rawWidth => Sigma (plan.selectedSignedTerms cube φ ord chart p fit W position sites edges ports table
    words good free count hp α ξ calibrated lit hd number gap i)
local_atom "tallySelected" =>
  plan.selectedSignedAssigned cube φ ord chart p fit W position sites edges ports table
    words good free count hp α ξ calibrated lit hd number gap

/-- The run on the complete selected expansion supplies exactly the path
and coefficient map consumed by the frozen site's realization. -/
noncomputable def selectedRunAsEnriched
    (run : reader.WiredPinExecution (cube.cubeID e) SparseExterior.driver G₁ args mac pub reg limit burst
      selectedPath tallySelected j) :
    reader.WiredPinExecution (cube.cubeID e) SparseExterior.driver G₁ args mac pub reg limit burst
      (EnrichedTape.assignedPath (cs:=cube.width) p fit W position free count M leaf rfl Y
        chart.preserves_paid Sum.inl hp.block packets put banks)
      (EnrichedTape.assigned (cs:=cube.width) p fit W position free count M leaf rfl Y
        chart.preserves_paid Sum.inl hp.block packets put banks ord) j :=
  run

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedReferenceFrame.lean
section

/-! # A single calibrated route layout for every exterior at the chosen declaration -/

namespace OAI
namespace Computability
namespace BorderVNP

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

/-- One actual return on the reference exterior fixes link widths and both
relay loads. Every other exterior sharing this header installs its own native
writer without a further choice of wire layout. -/
noncomputable def PreparationFrame.ofReferenceWriters
    (empty : ∀ x u, (epoch x u).val.1.flatMap TeamRAM.Event.choices=[])
    (done : ∀ x u, ReturnedWriters ar D pp lp owner decl group (PL u) (W x u))
    {α ξ : ℝ} {n₀ : ℕ} (fit : Diagonal.RouteTableInputs ar D α ξ n₀ w frame link)
    (teams : R+1=ar.teams)
    {reference : Exterior R r link → Bool} {referencePub : Fin (R+1) → Arg → Word w}
    {referenceMem : Fin (R+1) → Memory w}
    (calibrated : SharedRoutePrepared G pin reference wire D pp lp owner ar.cellBank ar.cellStride tab row
      referencePub referenceMem dst ib hb sb guess)
    (base : ∀ x u, (pub x u 0).val=frame)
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
  exact PreparationFrame.ofCompleteWriters G wire ar D pp lp owner decl group frame header len pin guess dst ib hb sb
    pub mac reg mem epoch published endReg out events W empty done teams fit.teams calibrated.widths
    (fit.tables pp lp).1 fit.ceiling calibrated.rowFit calibrated.capacity fit.frameBefore base pointers sources inputRoom
    subRoom frameFit cell key bits placement bounds slabs processors literal copied

/-- Physical addressing and memory readback of the selected writer on its
own exterior. The schedule includes exactly its epoch, directory publication
and ordered group scan. -/
structure PreparationFrame.WriterProjection (F : PreparationFrame G wire ar decl header pin pub mac reg mem) : Prop where
  table : F.tab=tab
  slot : F.row=row
  directory : F.dataDir=D
  privatePairs : F.privatePlacement=pp
  livePairs : F.livePlacement=lp
  owned : F.cellOwner=owner
  origin : F.origin=ar.cellBank
  stride : F.stride=ar.cellStride
  destination : F.destination=dst
  input : F.inputBase=ib
  column : F.columnBase=hb
  reference : F.referenceBase=sb
  guesses : F.guess=guess
  shared : F.rows=rows
  groupNumber : F.group=group
  anchor : F.anchor=0
  image : ∀ x u,F.source x u=readings (W x u).sharedInput
  stages : ∀ x u,F.schedule x u=SignedPrep.returnedSchedule (epoch x u) (published x u) (W x u)

set_option maxHeartbeats 1500000 in
/-- The actual reference-calibrated preparation exports the source memory,
schedule and every static field used by the later readback. No second
writer or new choice of a schedule is involved. -/
theorem PreparationFrame.reference_sources
    (empty : ∀ x u, (epoch x u).val.1.flatMap TeamRAM.Event.choices=[])
    (done : ∀ x u, ReturnedWriters ar D pp lp owner decl group (PL u) (W x u))
    {α ξ : ℝ} {n₀ : ℕ} (fit : Diagonal.RouteTableInputs ar D α ξ n₀ w frame link)
    (teams : R+1=ar.teams)
    {reference : Exterior R r link → Bool} {referencePub : Fin (R+1) → Arg → Word w}
    {referenceMem : Fin (R+1) → Memory w}
    (calibrated : SharedRoutePrepared G pin reference wire D pp lp owner ar.cellBank ar.cellStride tab row
      referencePub referenceMem dst ib hb sb guess)
    (base : ∀ x u, (pub x u 0).val=frame)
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
    let F := PreparationFrame.ofReferenceWriters G wire ar D pp lp owner decl group frame header len pin guess dst ib hb sb
      pub mac reg mem epoch published endReg out events W empty done fit teams calibrated base pointers sources inputRoom
      subRoom frameFit cell key bits placement bounds slabs processors literal copied
    PreparationFrame.WriterProjection G wire ar D pp lp owner decl group frame header pin guess dst ib hb sb pub mac reg mem
      epoch published endReg out events W F := by
  intro F
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalJointWriterProfile.lean
section

/-! # The reference writer on the physical profile of a joint signed return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open Routing RoutingISA.CompactMachine ProcessorSlots BorderVNP.Cube Physical Tally
open private schedule_native from OAI.Computability.BorderVNP.FragmentDirectoryInputArena

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {wire : WireLayout (R+1) r link} {header : List Bool} {ar : CubeArena.Layout}
    {decl : LengthDeclaration ar.n ar.header.d} {pin : Fin d → Bool}
variable {pub : HeaderExterior wire header → Fin (R+1) → Arg → Word w} {mac : HeaderExterior wire header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior wire header → Fin (R+1) → Bank w} {mem : HeaderExterior wire header → Fin (R+1) → Memory w}
    (F : PreparationFrame G wire ar decl header pin pub mac reg mem)
    (x : HeaderExterior wire header) {hardware : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    (B : ∀ u, BootedPinStart SparseExterior.driver G (pub x) hardware args pin x.val u)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
variable (a : PinStart.JointPrefix id (fun i => (B i).start))
local notation3 (prettyPrint := false) "vst(" i ")" => PinStart.visits id (fun k => (B k).start) (a i)
variable (installed : ∀ u, mac x u=install SparseExterior.driver n (B u).start.routines)
    (start : ∀ u, (reg x u,mem x u)=((B u).pins (a u).1).val.2)

include installed start in
/-- On its own substituted pins, the chronological joint return executes the
frame's silent schedule with exactly the same trace, registers, and memory. -/
theorem PreparationFrame.jointProfile (u : Fin (R+1)) :
    (F.schedule x u).val=(vst(u)).profile.val := by
  let actual : Returns (SignedPrep.schedule ar.n ar.K ar.h) (pub x u) (mac x u) (reg x u) (mem x u) :=
    ⟨(vst(u)).profile.val,by
      have regs : reg x u=((B u).pins (a u).1).val.2.1 := congrArg Prod.fst (start u)
      have ram : mem x u=((B u).pins (a u).1).val.2.2 := congrArg Prod.snd (start u)
      rw [installed u,regs,ram]
      exact (vst(u)).profile.property⟩
  exact congrArg Subtype.val (SignedPrep.return_eq_of_empty (pub x u) (mac x u) (schedule_native ..)
    (F.schedule x u) actual (F.empty x u))

variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)}
    {group : Fin ar.header.d → Fin (R+1)} {frame : ℕ} {guess : Fin (R+1) → ℕ → Bool}
    {dst ib hb sb : Fin (R+1) → ℕ}
    {epoch : ∀ y u, Returns epochPlacement (pub y u) (mac y u) (reg y u) (mem y u)}
    {published : ∀ y u, Returns Packing.Directory.ISA.program (pub y u) (mac y u)
      (epoch y u).val.2.1 (epoch y u).val.2.2}
    {endReg : HeaderExterior wire header → Fin (R+1) → Bank w} {out : HeaderExterior wire header → Fin (R+1) → Memory w}
    {events : HeaderExterior wire header → Fin (R+1) → List (TeamRAM.Event w)}
    {W : ∀ y u, WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) (pub y u) (mac y u)
      (published y u).val.2.1 (published y u).val.2.2 (events y u) (endReg y u) (out y u)}
    (chosen : PreparationFrame.WriterProjection G wire ar D pp lp owner decl group frame header pin guess dst ib hb sb
      pub mac reg mem epoch published endReg out events W F)

local_atom "entries" => List.length (D.directory pp lp)
local_atom "tab" => ar.table frame (entries+ar.header.d.choose 2)
local_atom "row" => RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h decl group
local_atom "shared" => ar.sharedRows frame (Fin.val (Prod.fst decl)) entries

include chosen installed start in
/-- The reference frame's physical table is ready on the actual memory seen
by every team in this joint prefix. Its emitted shared words come from the
original writer, with the same records and source pointers. -/
theorem PreparationFrame.WriterProjection.jointInitialized :
    SharedRoutePrepared G pin x.val wire D pp lp owner ar.cellBank ar.cellStride tab row (pub x)
      (fun u => (vst(u)).profile.val.2.2) dst ib hb sb guess ∧
    ∀ u, (vst(u)).profile.val.2=(endReg x u,out x u) ∧
      (shared).Emitted (readings (W x u).sharedInput) (readings (vst(u)).profile.val.2.2) := by
  have profile := F.jointProfile x B id a installed start
  have memory := funext fun u => congrArg (fun z => z.2.2) (profile u)
  constructor
  · simpa only [chosen.directory,chosen.privatePairs,chosen.livePairs,chosen.owned,chosen.origin,chosen.stride,
      chosen.table,chosen.slot,chosen.destination,chosen.input,chosen.column,chosen.reference,chosen.guesses,memory]
      using F.initialized x
  · intro u
    constructor
    · rw [←profile u,chosen.stages]
      rfl
    · simpa only [chosen.shared,chosen.image,profile] using F.emitted x u

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalReferenceDeclaredGroup.lean
section

/-! # The native reference group's owner on every matching declared selector -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Scatter Scatter.Assignment SignedPrep TeamRows JointHeader
open private declaredTeam_eq from OAI.Computability.BorderVNP.CubeRouteCompletedPreparation

variable {R r t pins link inner n w : ℕ} {Edge : Type} {G : Wiring R r t pins link inner n Edge}
    {wire : WireLayout (R+1) r link} (ar : CubeArena.Layout) {decl : LengthDeclaration ar.n ar.header.d}
    {header : List Bool} {pin : Fin pins → Bool} {pub : HeaderExterior wire header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior wire header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior wire header → Fin (R+1) → Bank w}
    {mem : HeaderExterior wire header → Fin (R+1) → Memory w}
    (F : PreparationFrame G wire ar decl header pin pub mac reg mem)
    {A : Type*} [Fintype A] (label : Fin ar.cells → Label (ar.n+1) ar.header.d)
    (recv : A → Fin ar.cells) (width : A → ℕ)

local_atom "who" => greedyOwner R ar.b ar.s label recv width

/-- The declaration stored in the reference frame suffices to identify the
group on every routed selector in its fibre: the field may vary across
declarations, while the selector may vary within one declaration. -/
theorem PreparationFrame.groupMap (scheduled : F.group=declaredTeam ar decl label recv width R)
    (q : Declared ar who decl) : F.group=who q.val.1 := by
  have shape : Routed.trueDeclaration ar.b ar.s q.val.1=decl := q.property
  have owner := declaredTeam_eq (R:=R) ar (Routed.trueDeclaration ar.b ar.s q.val.1) label recv width
    (Routed.physicalShared who q.val)
  exact scheduled.trans ((congrArg (fun d => declaredTeam ar d label recv width R) shape).symm.trans owner)

/-- Read the actual group numbers in the installed reference RAM and use
the native scheduler's image of the advertised rows. This identifies the
owner on the exact selected routed tuple before using a post-call receipt. -/
theorem PreparationFrame.groupMap_of_stored {head : ℕ} {before after : ℕ → ℕ}
    (result : GroupWeights.ScheduleResult (LocalRow.weightLayout ar head decl.1.val)
      (LocalRow.teamLayout ar R) before after)
    (image : GroupWeights.PhysicalImage (LocalRow.weightLayout ar head decl.1.val) before ar.header.blocks ar.b
      ar.K ar.h decl label recv width)
    (stored : ∀ g : Fin ar.header.d, after (ar.ownerBase+g.val)=(F.group g).val)
    (q : Declared ar who decl) : F.group=who q.val.1 := by
  apply F.groupMap ar label recv width _ q
  exact declared_owner_of_native_schedule result decl label recv width image F.group stored

end TeamContraction

end BorderVNP
end Computability
end OAI

end
