-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.DiagonalRegisteredPacketReports
import OAI.Computability.BorderVNP.DiagonalSignedRetainedPacket
import OAI.Computability.BorderVNP.DiagonalAdmittedSourceCuts
import OAI.Computability.BorderVNP.RoutingISASignedReaderSources
import OAI.Computability.BorderVNP.DiagonalCalendarCheckedOperation
import OAI.Computability.BorderVNP.DiagonalRoutedReportCutSupport

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalSelectedReturnedFinish.lean
section

/-! # The canonical positive finish on a selected original signed assignment -/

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
    (parameters : RoutingISA.SignedTaskArena.Parameters)
    (param : PairedParameters k s ≃ Fin parameters.parameters)
    (scalar : Gadget ≃ Fin parameters.report.gadgets)
    {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
local_atom "code" => param.toEmbedding.trans Fin.valEmbedding
local_atom "num" => scalar.toEmbedding.trans Fin.valEmbedding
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
    (pos : e.Entry → Gadget)
local_atom "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local_atom "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local_atom "M" => (C).machine
local_atom "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
local_atom "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local_atom "net" => EnrichedTape.network (pins := pins) p fit position free count M leaf rfl q
local_atom "host" => ((Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2))).symm.toEmbedding.trans
  (enrichedOuterHosts M leaf q).site)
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

local_atom "B" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap

variable (arenaBase profileBits : ℕ)
local_atom "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local_atom "task" => (SignedTaskArena.Layout.mk arena (cube.cubeID e) parameters)
variable (frame origin : ℕ)
local_atom "chart" =>
  reportLayout (task).before (task).after frame
    (RoutingOutputs.controlsBase origin (arena).cables cells (deliveries).entries ((R+1)*tiles))
    parameters.parameters parameters.siteWidth parameters.bodyCap (arena).stop
local_atom "home" => fun j : Fin (deliveries).entries => (B).cell (original j)
local_atom "charges" => placedSize net (B).programs
local_atom "sourceSlot" => fun j : Fin (deliveries).entries =>
  (arena).cellBank+(home j).val*(arena).cellStride+
    (RoutingOutputs.NativeDemands.destination net cell edge port deliveries original live gap (.inl j)).2
local_atom "boxStart" => fun j : Fin (deliveries).entries =>
  siteBase net (B).cell (home j) (B).siteID charges (Subtype.mk (original j) rfl)
local_atom "bundleIdx" =>
  (descriptionOrder (leaf).val.pack ((fan S)^T) tiles (deliveries).entries rfl order).trans
    (Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2)))


open BorderVNP.Cube.Physical.NativeLedger EnrichedTape
attribute [local instance] WiredWitness.reportDeckEq

attribute [local instance] frozenLedgerTeams

local_atom "coreRows" => fun c : Fin (B).cells =>
  (BundleDirectory.sourceRows home c.val).map (fun j => W.seedCoreBundle position code sites edges ports
    (bundleIdx j).2 (sourceSlot j) (boxStart j) copies)
local notation3 (prettyPrint := false) "rr(" v ")" => plan.signedReceivedRows p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits (fun _ => frame)
  (fun _ => origin) (v).val
variable (pin : Ports (fun _ : FreeBlock R (GridHosts.tileCount (Fintype.card (Cube D)) d) =>
    GridHosts.inputBlockWidth r (k+1) (Fintype.card (Cube D)) d))
    (cursor : Fin (R+1) → ReportCursor)
local notation3 (prettyPrint := false) "currentPath(" v "," raw ")" => rawPath net (B).cell (B).edgeID (B).programs (B).owners (v).val raw
local_atom "stageWidth" => plan.signedCore_widths p fit W position code sites edges ports
  table words good seeds free count pos num hp q cube α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "assignment(" v "," raw ")" => extractBottom net (B).cell (B).siteID charges (B).owners
  slabs (fun _ => copies) (fun _ j => retainedLocation net (B).programs host slabs (fun _ => copies) stageWidth j) (v).val raw
local notation3 (prettyPrint := false) "traced(" v "," raw ")" =>
  EnrichedTape.tags p fit W position free count M leaf rfl y hy pos hp.block q (hidden (assignment(v,raw)))
local notation3 (prettyPrint := false) "numTags(" v "," raw ")" => numberTables param scalar (traced(v,raw)).tags
local notation3 (prettyPrint := false) "numWords(" v "," raw ")" => (traced(v,raw)).words.number
  (SewnTape.teamNumber (fan S) T copies R count) param scalar

local notation3 (prettyPrint := false) "visitOwner(" v "," raw ")" => plan.signedReportVisitOwner p fit W position
  parameters param scalar sites edges ports table words good seeds free count pos hp q cube α ξ calibrated lit hd number
  arenaBase profileBits frame origin v raw
local notation3 (prettyPrint := false) "batchCells(" v "," raw ")" =>
  (rr(v)).assigned net (B).cell (B).siteID (B).edgeID (B).portID (B).programs (B).owners (B).slot pin (B).owner
    coreRows (v).val raw

open RoutingISA.Evaluator TeamContraction.JointHeader CompactMachine CellMacro.Generator DiagonalTallyCellReports
open VPVNP.BurstRAM

local_atom "ctl" =>
  RoutingOutputs.controlsBase origin (arena).cables cells (deliveries).entries ((R+1)*tiles)
local notation3 (prettyPrint := false) "chartAt" f =>
  DiagonalTallyAllocation.reportLayout (task).before (task).after f ctl parameters.parameters
    parameters.siteWidth parameters.bodyCap (arena).stop
local notation3 (prettyPrint := false) "srcEquiv(" v "," raw ")" =>
  (rr(v)).physicalReportEquiv net (B).cell (B).siteID (B).edgeID (B).portID (B).programs (B).owners
    (B).slot pin (B).owner coreRows (v).val raw (rr(v)).cells (fun _ => rfl)
local notation3 (prettyPrint := false) "counts(" v "," raw "," gid ")" =>
  physicalRow (B).slot (numTags(v,raw)) pin
    (fun (_ : BorderVNP.Cube.Packet (task).cube.n (task).cube.header.d (task).cube.header.blocks) => gid)
    (numWords(v,raw)) (packed).label ((B).owners (v).val.1) (currentPath(v,raw))

include cursor in
/-- The canonical reports of the checked selected source provide every
semantic operand at every proposed subtotal. The finite tapes in the prefix
runs are the actual inverse proposals in their physical owner order. -/
theorem signedReceived_returnedFinish
    {clockWidth inputNumber reserve₀ groups₀ cap₀ tallyWidth : ℕ} {gen : Fragment IO}
    (v : (B).Route cube.width) (raw : (B).Bank)
    (X : UncheckedCandidate (task).id gen inputNumber clockWidth (R+1) (task).dim tallyWidth)
    (hdr : PositiveFields reserve₀ (task).cube.n groups₀ cap₀ (R+1) (task).dim tallyWidth)
    (common : X.layout=fun _ => chart) (assigned : HEq X.assigned (batchCells(v,raw)))
    (startup : Fin (R+1) → TeamContraction.ProcessorSlots.StartupArena)
    (gid : TableEntry (task).cube.n (task).cube.b (task).cube.h (task).cube.K (task).cube.s →
      Fin parameters.report.gadgets)
    (pubFrame : ∀ (ok : ∀ u c,c∈X.assigned u → c.Passing clockWidth inputNumber)
      (cc : Fin ((R+1)*(task).dim*tallyWidth) → Bool) (t : Fin (R+1)),
      frame=((X.team (canonicalReports X.assigned ok) cc t).pub 0).val)
    (runs : ∀ (ok : ∀ u c,c∈X.assigned u → c.Passing clockWidth inputNumber) cc t,
      let reports := canonicalReports X.assigned ok
      let team := X.team reports cc t
      let pr := (X.candidate reports cc).1 t
      let layout := congrArg (fun f => chartAt f) (pubFrame ok cc t)
      let src := (srcEquiv(v,raw)).symm (reportsOfSameRows common assigned reports)
      let tapes := fun u => (reportAssignmentEquiv ((rr(v)).cells u)).symm (src u)
      PrefixFinishRun task team pr ctl parameters.siteWidth parameters.bodyCap gid ((B).owners v.val.1)
        (currentPath(v,raw)) ((rr(v)).atLayout layout) t ((rr(v)).tapesAtLayout layout tapes)
        (startup t) (hdr.withSubtotals cc))
    (numbered : Fin (R+1) → Fin (task).dim → ℕ) (sameCounts : counts(v,raw,gid)=numbered)
    (bound : ∀ t i,numbered t i<2^clockWidth) : X.ReturnedFinish hdr numbered (fun _ => task) startup := by
  refine returnedFinish_of_canonicalReaders task X hdr (B).slot (numTags(v,raw)) pin gid (numWords(v,raw))
    (packed).label ((B).owners v.val.1) (currentPath(v,raw)) ctl parameters.siteWidth parameters.bodyCap
    startup frame (rr(v)) (fun native => (srcEquiv(v,raw)).symm (reportsOfSameRows common assigned native))
    (visitOwner(v,raw)) pubFrame runs ?_ numbered sameCounts bound
  intro ok t
  have pass := passing_of_same_rows common.symm assigned.symm ok
  let readAt (r₀ : NativeReports (batchCells(v,raw))) :=
    (rr(v)).pathReportReaders (N := net) («cell» := (B).cell) («B» := Nat.clog 2 (r*(2*k+1)+1))
      (B).slot (numTags(v,raw)) pin (numWords(v,raw)) (packed).label ((B).owners v.val.1)
      (currentPath(v,raw)) (visitOwner(v,raw)) ((rr(v)).sourceReportStream ((srcEquiv(v,raw)).symm r₀))
      (fun _ => 0) t
  have read : readAt (canonicalReports (batchCells(v,raw)) pass) :=
    plan.signedCanonicalReportReaders p fit W position parameters param scalar sites edges ports table words
      good seeds free count y hy pos hp q cube α ξ calibrated lit hd number arenaBase profileBits frame origin
      pin cursor v raw pass t
  exact Eq.mpr (congrArg readAt (canonicalReports_sameRows common assigned ok)) read

/-- The typed raw runs on the one original received directory, with the
actual frame, proposal inverse, and full finite tape of each processor. -/
noncomputable abbrev signedReceivedPrefixRuns
    {clockWidth inputNumber reserve₀ groups₀ cap₀ tallyWidth : ℕ} {gen : Fragment IO}
    (v : (B).Route cube.width) (raw : (B).Bank)
    (X : UncheckedCandidate (task).id gen inputNumber clockWidth (R+1) (task).dim tallyWidth)
    (hdr : PositiveFields reserve₀ (task).cube.n groups₀ cap₀ (R+1) (task).dim tallyWidth)
    (common : X.layout=fun _ => chart) (assigned : HEq X.assigned (batchCells(v,raw)))
    (startup : Fin (R+1) → TeamContraction.ProcessorSlots.StartupArena)
    (gid : TableEntry (task).cube.n (task).cube.b (task).cube.h (task).cube.K (task).cube.s →
      Fin parameters.report.gadgets)
    (pubFrame : ∀ (ok : ∀ u c,c∈X.assigned u → c.Passing clockWidth inputNumber)
      (cc : Fin ((R+1)*(task).dim*tallyWidth) → Bool) (t : Fin (R+1)),
      frame=((X.team (canonicalReports X.assigned ok) cc t).pub 0).val) :=
  ∀ (ok : ∀ u c,c∈X.assigned u → c.Passing clockWidth inputNumber) cc t,
      let reports := canonicalReports X.assigned ok
      let team := X.team reports cc t
      let pr := (X.candidate reports cc).1 t
      let layout := congrArg (fun f => chartAt f) (pubFrame ok cc t)
      let src := (srcEquiv(v,raw)).symm (reportsOfSameRows common assigned reports)
      let tapes := fun u => (reportAssignmentEquiv ((rr(v)).cells u)).symm (src u)
      PrefixFinishRun task team pr ctl parameters.siteWidth parameters.bodyCap gid ((B).owners v.val.1)
        (currentPath(v,raw)) ((rr(v)).atLayout layout) t ((rr(v)).tapesAtLayout layout tapes)
        (startup t) (hdr.withSubtotals cc)

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedPrefixProtected.lean
section

/-! # Protected completion from the native cuts of the selected frozen run -/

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
set_option Elab.async false
set_option maxHeartbeats 2400000
attribute [local irreducible] Nat.clog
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
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)
    (reportArena : RoutingISA.CubeArena.Layout) (dirs : RoutingISA.SignedTaskArena.GeometryDirectories)
    (bundles marked expBits reportWord headerSize body : ℕ)
local_atom "params" => RoutingISA.SignedTaskArena.physicalParameters reportArena dirs
  (k+1) bundles marked (pairedTableParameters (k+1) s) expBits (Fintype.card (scalarIDs)) reportWord headerSize body
local_atom "gap" => (params).privateGap

attribute [local instance] selectedBatchFinite

local_atom "banks" => canonicalBank (G := G₁) hp.block (GridHosts.gridRoom G₁ Fintype.card_pos)
local_atom "tags" => EnrichedTape.tags (Gadget := scalarIDs) p fit W position free count M leaf rfl
  Y chart.preserves_paid Sum.inl hp.block
local_atom "dir" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count Sum.inl num hp
local_atom "put" => (Sum.inr : TableEntry cube.pred cube.b cube.h cube.copies cube.width → scalarIDs)



open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CellMacro.Generator TeamContraction.JointHeader TeamContraction.ProcessorSlots
open BorderVNP.Epoch.Round

variable {extra phase deg Q scaleA scaleB scaleJ : ℕ} (scales : EpochScales S (cube.pred+1) extra)
    (b : JointSchedule.{0} scales (phase+1) deg Q scaleA scaleB scaleJ)
    (room : ReaderTallyInputsAt cube b (k+1)) (batchEq : r=stretch b.ρ (k+1)) (stateEq : s=stretch b.σ (k+1))
    (teamsEq : R=b.physical.teamsPred (k+1)) (alpha : α=scales.α) (fraction : ξ=(scales.τ:ℝ)/5)
    (fields : RecordData (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))
      d order position copies table words).pack.layout) {startCap : ℕ}
    (cover : (CoverScale.sites (Cube D) (d+1):ℝ) ≤ r*((k+1:ℕ):ℝ)^(9/10:ℝ))
    (small : 1+startCap ≤ TeamScales.width (k+1) (1/2:ℝ))
    (bound : PhysicalEpochs.SiteCap (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))
      d order position copies table words).route fields true startCap) (time : T≤epochs scales.τ (k+1))
    {reserve groups capacity : ℕ}
    {gen : CellMacro.Generator.Fragment IO}
    (X : UncheckedCandidate (cube.cubeID e) gen (k+1) (b.physical.word (k+1)) (R+1)
      (pairedTableParameters (k+1) s + Fintype.card (e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      (b.physical.tally (k+1)))
    (hdr : PositiveFields reserve cube.pred groups capacity (R+1)
      (pairedTableParameters (k+1) s + Fintype.card (e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      (b.physical.tally (k+1)))
    (startup : Fin (R+1) → StartupArena)

local_atom "counts" => signedTermCounts plan cube φ ord chart p fit W position sites edges ports table
  words good free count hp α ξ calibrated lit hd number gap
local_atom "totals" => signedTermTotals plan cube φ ord chart p fit W position sites edges ports table
  words good free count hp α ξ calibrated lit hd number gap

variable (arenaBase profileBits : ℕ) (frame origin : ℕ)
local_atom "charge" => S.publicProgramFactor^T*initialMass (D:=D) (k+1) r d copies header
local_atom "seedCap" => DeckGrid.seedBoxCapacity (k+1) r axes d (Fintype.card (DeckGrid.Direction axes))
local_atom "mark" => signedMarkedLimit copies seedCap
  ((birthWordCoefficient e+8)*(Packing.BankCharges.bound e+1)*(S.populationFactor+2)) charge
local_atom "prRows" => 16*(e.count+1)
local_atom "fifth" => TeamScales.width (k+1) (1/5)
local_atom "fourth" => TeamScales.width (k+1) (1/4)
local notation3 (prettyPrint := false) "Bq" q => dir q cube α ξ calibrated lit hd number gap
local_atom "selectedPath" => signedDecodedPath plan cube φ ord chart p fit W position sites edges ports table
  words good seeds free count hp α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "selectedCells" q => signedAssignedCells plan p fit W position code sites edges ports table words good seeds
  free count Sum.inl num hp q cube α ξ calibrated lit hd number params arenaBase profileBits (fun _ => frame) (fun _ => origin)

local_atom "labels" => ParseTable.numberedLabelEquiv ord k s
local_atom "scalars" => Fintype.equivFin (scalarIDs)
local_atom "gid" => (scalars) ∘ put
open Packing.DeckGrid Packing.RoutingOutputs.NativeDemands
local_atom "seedBlock" => GridHosts.inputBlockWidth r (k+1) axes d
local_atom "desc" => seedDescriptionWidth (k+1) r axes d (header*logWidth r (k+1)) (BottomGridBank.bodyBudget seedCap)
local_atom "deliveries" => freeDirectory R r ((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))
  link tiles seedBlock ((fan S)^T*tiles) desc
local_atom "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local_atom "theTask" => SignedTaskArena.Layout.mk arena (cube.cubeID e) params

include room batchEq stateEq teamsEq alpha fraction fields cover small bound time in
/-- The original signed route and bank produce their original exponent vector
on the genuine selected machine. Each raw prefix is supplied by the issued
call setup and returns on its own finite tape. All report semantics and both
the individual and full-sum word bounds come from the original frozen term. -/
theorem signedReceived_protectedCompletion_ofPrefixFinishRuns
    (hm : 0 < m) (hr : 0 < r) (short : GridHosts.inputBlockWidth r (k+1) axes d ≤ link)
    (gpos : 0<(params).report.gadgets) (fits : ∀ z : e.Entry,(num (Sum.inl z))≤(params).report.gadgets-1)
    {cost breadth exponent steps : ℕ}
    (scale : SignedReceivedScale fifth fourth (params).report.countWidth (params).report.gadgets charge
      (max (tableLimit e) (max 8 seedCap)) mark (cost*(logWidth r (k+1)+1)^exponent))
    (scheduled : PrivateCellBudgetAt 3076 (tableLimit e) (breadth+10) (steps+1) prRows cost exponent (k+1) r)
    (idBound : ((params).report.gadgets-1).size+1≤breadth*(logWidth r (k+1)+1)^steps)
    (wordEq : (params).report.countWidth=b.physical.word (k+1))
    (raw : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) (q : Hist)
    (v : {v : (Bq q).Route cube.width × (Bq q).Bank // (Bq q).Guard (banks raw) v})
    (same : X.UsesRows ((selectedCells q) (banks raw) v.val (Bq q).owner))
    (pubFrame : ∀ (ok : ∀ u c,c∈X.assigned u → c.Passing (b.physical.word (k+1)) (k+1)) cc t,
      frame=((X.team (DiagonalTallyCellReports.canonicalReports X.assigned ok) cc t).pub 0).val)
    (run : plan.signedReceivedPrefixRuns p fit W position params labels scalars sites edges ports table words
      good seeds free count Sum.inl hp q cube α ξ calibrated lit hd number arenaBase profileBits frame origin
      (banks raw) v.val.1 v.val.2 X hdr same.1 same.2 startup gid pubFrame) :
    let path := selectedPath raw q v
    ∃ H : X.Completion hdr,H.rows=counts raw path ∧ (∀ proposal t,H.Protected X proposal t theTask (startup t)) ∧
      ∀ c,(∑ t,H.rows t c)=totals raw path c := by
  let path := selectedPath raw q v
  have eq := plan.signedDecodedTerm_sameCounts cube φ ord chart p fit W position sites edges ports table
    words good seeds free count hp α ξ calibrated lit hd number gap q raw v
  have word := (plan.signedTermCounts_word cube φ ord chart p fit W position sites edges ports table words
    good free count hp α ξ calibrated lit hd number gap scales b room batchEq stateEq teamsEq alpha fraction
    fields cover small bound time raw path).1
  have hw : b.physical.tally (k+1)=b.physical.word (k+1) :=
    (b.sizes (Nat.succ_pos k)).2.2.2.1.trans (b.sizes (Nat.succ_pos k)).2.2.1.symm
  rw [hw] at word
  have returned := plan.signedReceived_returnedFinish p fit W position params labels scalars sites edges ports
    table words good seeds free count Y chart.preserves_paid Sum.inl hp q cube α ξ calibrated lit hd number
    arenaBase profileBits frame origin (banks raw) (fun _ => (theTask).after.reportCursor) v.val.1 v.val.2
    X hdr same.1 same.2 startup gid pubFrame run (counts raw path) eq word
  exact plan.signedReceived_protectedCompletion cube φ ord chart p fit W position sites edges ports table words
    good seeds free count hp α ξ calibrated lit hd number params scales b room batchEq stateEq teamsEq alpha
    fraction fields cover small bound time X hdr (fun _ => theTask) startup arenaBase profileBits
    (fun _ => frame) (fun _ => origin) hm hr short gpos fits scale scheduled idBound wordEq raw q v
    (Bq q).owner (Bq q).owner_site same returned

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedSubstantiatedWidth.lean
section

/-! # Original guarded completions at the deployed public word width -/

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
set_option Elab.async false
set_option maxHeartbeats 2400000
attribute [local irreducible] Nat.clog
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
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)
    (reportArena : RoutingISA.CubeArena.Layout) (dirs : RoutingISA.SignedTaskArena.GeometryDirectories)
    (bundles marked expBits reportWord headerSize body : ℕ)
local_atom "params" => RoutingISA.SignedTaskArena.physicalParameters reportArena dirs
  (k+1) bundles marked (pairedTableParameters (k+1) s) expBits (Fintype.card (scalarIDs)) reportWord headerSize body
local_atom "gap" => (params).privateGap

attribute [local instance] selectedBatchFinite

local_atom "banks" => canonicalBank (G := G₁) hp.block (GridHosts.gridRoom G₁ Fintype.card_pos)
local_atom "tags" => EnrichedTape.tags (Gadget := scalarIDs) p fit W position free count M leaf rfl
  Y chart.preserves_paid Sum.inl hp.block
local_atom "dir" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count Sum.inl num hp
local_atom "put" => (Sum.inr : TableEntry cube.pred cube.b cube.h cube.copies cube.width → scalarIDs)



open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CellMacro.Generator TeamContraction.JointHeader TeamContraction.ProcessorSlots
open BorderVNP.Epoch.Round

variable {extra phase deg Q scaleA scaleB scaleJ : ℕ} (scales : EpochScales S (cube.pred+1) extra)
    (b : JointSchedule.{0} scales (phase+1) deg Q scaleA scaleB scaleJ)
    (room : ReaderTallyInputsAt cube b (k+1)) (batchEq : r=stretch b.ρ (k+1)) (stateEq : s=stretch b.σ (k+1))
    (teamsEq : R=b.physical.teamsPred (k+1)) (alpha : α=scales.α) (fraction : ξ=(scales.τ:ℝ)/5)
    (fields : RecordData (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))
      d order position copies table words).pack.layout) {startCap : ℕ}
    (cover : (CoverScale.sites (Cube D) (d+1):ℝ) ≤ r*((k+1:ℕ):ℝ)^(9/10:ℝ))
    (small : 1+startCap ≤ TeamScales.width (k+1) (1/2:ℝ))
    (bound : PhysicalEpochs.SiteCap (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))
      d order position copies table words).route fields true startCap) (time : T≤epochs scales.τ (k+1))
    {reserve groups capacity : ℕ}
    {gen : CellMacro.Generator.Fragment IO}
    {digits : ℕ}
    (X : UncheckedCandidate (cube.cubeID e) gen (k+1) (b.physical.word (k+1)) (R+1)
      (pairedTableParameters (k+1) s + Fintype.card (e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      digits)
    (hdr : PositiveFields reserve cube.pred groups capacity (R+1)
      (pairedTableParameters (k+1) s + Fintype.card (e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      digits)
    (startup : Fin (R+1) → StartupArena)

local_atom "counts" => signedTermCounts plan cube φ ord chart p fit W position sites edges ports table
  words good free count hp α ξ calibrated lit hd number gap
local_atom "totals" => signedTermTotals plan cube φ ord chart p fit W position sites edges ports table
  words good free count hp α ξ calibrated lit hd number gap

variable (arenaBase profileBits : ℕ) (frame origin : ℕ)
local_atom "charge" => S.publicProgramFactor^T*initialMass (D:=D) (k+1) r d copies header
local_atom "seedCap" => DeckGrid.seedBoxCapacity (k+1) r axes d (Fintype.card (DeckGrid.Direction axes))
local_atom "mark" => signedMarkedLimit copies seedCap
  ((birthWordCoefficient e+8)*(Packing.BankCharges.bound e+1)*(S.populationFactor+2)) charge
local_atom "prRows" => 16*(e.count+1)
local_atom "fifth" => TeamScales.width (k+1) (1/5)
local_atom "fourth" => TeamScales.width (k+1) (1/4)
local notation3 (prettyPrint := false) "Bq" q => dir q cube α ξ calibrated lit hd number gap
local_atom "selectedPath" => signedDecodedPath plan cube φ ord chart p fit W position sites edges ports table
  words good seeds free count hp α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "selectedCells" q => signedAssignedCells plan p fit W position code sites edges ports table words good seeds
  free count Sum.inl num hp q cube α ξ calibrated lit hd number params arenaBase profileBits (fun _ => frame) (fun _ => origin)

local_atom "labels" => ParseTable.numberedLabelEquiv ord k s
local_atom "scalars" => Fintype.equivFin (scalarIDs)
local_atom "gid" => (scalars) ∘ put
open Packing.DeckGrid Packing.RoutingOutputs.NativeDemands
local_atom "seedBlock" => GridHosts.inputBlockWidth r (k+1) axes d
local_atom "desc" => seedDescriptionWidth (k+1) r axes d (header*logWidth r (k+1)) (BottomGridBank.bodyBudget seedCap)
local_atom "deliveries" => freeDirectory R r ((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))
  link tiles seedBlock ((fan S)^T*tiles) desc
local_atom "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local_atom "theTask" => SignedTaskArena.Layout.mk arena (cube.cubeID e) params

local_atom "emitted" => signedRecoveredCounts plan cube φ ord chart p fit W position
  sites edges ports table words good seeds free count hp α ξ calibrated lit hd number gap

include room batchEq stateEq teamsEq alpha fraction fields cover small bound time in
/-- Changing from the calibrated tally width to its equal deployed width
retains the original candidate, source report, input run and output monomial. -/
theorem signedSubstantiatedAtWidth (digitsEq : digits=b.physical.tally (k+1))
    (hm : 0 < m) (hr : 0 < r) (short : GridHosts.inputBlockWidth r (k+1) axes d ≤ link)
    (gpos : 0<(params).report.gadgets) (fits : ∀ z : e.Entry,(num (Sum.inl z))≤(params).report.gadgets-1)
    {cost breadth exponent steps : ℕ}
    (scale : SignedReceivedScale fifth fourth (params).report.countWidth (params).report.gadgets charge
      (max (tableLimit e) (max 8 seedCap)) mark (cost*(logWidth r (k+1)+1)^exponent))
    (scheduled : PrivateCellBudgetAt 3076 (tableLimit e) (breadth+10) (steps+1) prRows cost exponent (k+1) r)
    (idBound : ((params).report.gadgets-1).size+1≤breadth*(logWidth r (k+1)+1)^steps)
    (wordEq : (params).report.countWidth=b.physical.word (k+1))
    (raw : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) (q : Hist)
    (v : {v : (Bq q).Route cube.width × (Bq q).Bank // (Bq q).Guard (banks raw) v})
    (same : X.UsesRows ((selectedCells q) (banks raw) v.val (Bq q).owner))
    (pubFrame : ∀ (ok : ∀ u c,c∈X.assigned u → c.Passing (b.physical.word (k+1)) (k+1)) cc t,
      frame=((X.team (DiagonalTallyCellReports.canonicalReports X.assigned ok) cc t).pub 0).val)
    (installed : SignedTaskArena.Layout) (layoutEq : installed=theTask)
    (run : plan.signedReceivedPrefixRuns p fit W position params labels scalars sites edges ports table words
      good seeds free count Sum.inl hp q cube α ξ calibrated lit hd number arenaBase profileBits frame origin
      (banks raw) v.val.1 v.val.2 X hdr same.1 same.2 startup gid pubFrame) :
    let path := selectedPath raw q v
    ∃ H : X.Completion hdr,H.rows=emitted q raw v.val ∧ (∀ proposal t,H.Protected X proposal t installed (startup t)) ∧
      ∀ c,(∑ t,H.rows t c)=totals raw path c := by
  subst digits
  have original := plan.signedReceived_protectedCompletion_ofPrefixFinishRuns cube φ ord chart p fit W position
    sites edges ports table words good seeds free count hp α ξ calibrated lit hd number reportArena dirs
    bundles marked expBits reportWord headerSize body scales b room batchEq stateEq teamsEq alpha fraction fields
    cover small bound time X hdr startup arenaBase profileBits frame origin
    hm hr short gpos fits scale scheduled idBound wordEq raw q v same pubFrame run
  obtain ⟨H,rows,kept,columns⟩ := original
  have recovered := plan.signedDecodedTerm_sameCounts cube φ ord chart p fit W position sites edges ports table
    words good seeds free count hp α ξ calibrated lit hd number gap q raw v
  exact ⟨H,rows.trans recovered.symm,fun c t =>
    Eq.mpr (congrArg (fun l => H.Protected X c t l (startup t)) layoutEq) (kept c t),columns⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedSubstantiatedRequest.lean
section

/-! # The completion statement at a fixed original source and layout -/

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
-- These local notations are also used in later section-variable types.
set_option hygiene false
set_option Elab.async false
set_option maxHeartbeats 2400000
attribute [local irreducible] Nat.clog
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
local notation3 (prettyPrint := false) "pins" => (pairedTableParameters (k+1) s+2)*pin
local notation3 (prettyPrint := false) "scalarIDs" => e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "code" => (ParseTable.numberedLabelEquiv ord k s).toEmbedding.trans Fin.valEmbedding
local notation3 (prettyPrint := false) "num" => (Fintype.equivFin (scalarIDs)).toEmbedding.trans Fin.valEmbedding
local notation3 (prettyPrint := false) "axes" => Fintype.card (Cube D)
local notation3 (prettyPrint := false) "tiles" => GridHosts.tileCount axes d
local notation3 (prettyPrint := false) "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d order position copies).Tables K)
local notation3 (prettyPrint := false) "M" => plan.compiled.machine
local notation3 (prettyPrint := false) "mass" => initialMass (D:=D) (k+1) r d copies header
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := 60*logWidth r (k+1)) (boundaryBudget S mass)
variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
local notation3 (prettyPrint := false) "Hist" => (packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).Index
variable (hp : (fieldSewParams (SewnTape.wiring p fit free ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d).Valid)
    (α ξ : ℝ) (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)
    (reportArena : RoutingISA.CubeArena.Layout) (dirs : RoutingISA.SignedTaskArena.GeometryDirectories)
    (bundles marked expBits reportWord headerSize body : ℕ)
local notation3 (prettyPrint := false) "params" => RoutingISA.SignedTaskArena.physicalParameters reportArena dirs
  (k+1) bundles marked (pairedTableParameters (k+1) s) expBits (Fintype.card (scalarIDs)) reportWord headerSize body
local notation3 (prettyPrint := false) "gap" => (params).privateGap

attribute [local instance] selectedBatchFinite

local notation3 (prettyPrint := false) "banks" => canonicalBank (G := G₁) hp.block (GridHosts.gridRoom G₁ Fintype.card_pos)
local notation3 (prettyPrint := false) "dir" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count Sum.inl num hp


open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CellMacro.Generator TeamContraction.JointHeader TeamContraction.ProcessorSlots
open BorderVNP.Epoch.Round

variable {extra phase deg Q scaleA scaleB scaleJ : ℕ} (scales : EpochScales S (cube.pred+1) extra)
    (b : JointSchedule.{0} scales (phase+1) deg Q scaleA scaleB scaleJ)
    (room : ReaderTallyInputsAt cube b (k+1)) (batchEq : r=stretch b.ρ (k+1)) (stateEq : s=stretch b.σ (k+1))
    (teamsEq : R=b.physical.teamsPred (k+1)) (alpha : α=scales.α) (fraction : ξ=(scales.τ:ℝ)/5)
    (fields : RecordData (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))
      d order position copies table words).pack.layout) {startCap : ℕ}
    (cover : (CoverScale.sites (Cube D) (d+1):ℝ) ≤ r*((k+1:ℕ):ℝ)^(9/10:ℝ))
    (small : 1+startCap ≤ TeamScales.width (k+1) (1/2:ℝ))
    (bound : PhysicalEpochs.SiteCap (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))
      d order position copies table words).route fields true startCap) (time : T≤epochs scales.τ (k+1))
    {reserve groups capacity : ℕ}
    {gen : CellMacro.Generator.Fragment IO}
    {digits : ℕ}
    (X : UncheckedCandidate (cube.cubeID e) gen (k+1) (b.physical.word (k+1)) (R+1)
      (pairedTableParameters (k+1) s + Fintype.card (e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      digits)
    (hdr : PositiveFields reserve cube.pred groups capacity (R+1)
      (pairedTableParameters (k+1) s + Fintype.card (e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      digits)
    (startup : Fin (R+1) → StartupArena)

variable (arenaBase profileBits : ℕ) (frame origin : ℕ)
local notation3 (prettyPrint := false) "charge" => S.publicProgramFactor^T*initialMass (D:=D) (k+1) r d copies header
local notation3 (prettyPrint := false) "seedCap" => DeckGrid.seedBoxCapacity (k+1) r axes d (Fintype.card (DeckGrid.Direction axes))
local notation3 (prettyPrint := false) "mark" => signedMarkedLimit copies seedCap
  ((birthWordCoefficient e+8)*(Packing.BankCharges.bound e+1)*(S.populationFactor+2)) charge
local notation3 (prettyPrint := false) "prRows" => 16*(e.count+1)
local notation3 (prettyPrint := false) "fifth" => TeamScales.width (k+1) (1/5)
local notation3 (prettyPrint := false) "fourth" => TeamScales.width (k+1) (1/4)
local notation3 (prettyPrint := false) "Bq" q => dir q cube α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "selectedCells" q => signedAssignedCells plan p fit W position code sites edges ports table words good seeds
  free count Sum.inl num hp q cube α ξ calibrated lit hd number params arenaBase profileBits (fun _ => frame) (fun _ => origin)

open Packing.DeckGrid Packing.RoutingOutputs.NativeDemands
local notation3 (prettyPrint := false) "seedBlock" => GridHosts.inputBlockWidth r (k+1) axes d
local notation3 (prettyPrint := false) "desc" => seedDescriptionWidth (k+1) r axes d (header*logWidth r (k+1)) (BottomGridBank.bodyBudget seedCap)
local notation3 (prettyPrint := false) "deliveries" => freeDirectory R r ((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))
  link tiles seedBlock ((fan S)^T*tiles) desc
local notation3 (prettyPrint := false) "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "theTask" => SignedTaskArena.Layout.mk arena (cube.cubeID e) params

variable (digitsEq : digits=b.physical.tally (k+1))
    (hm : 0 < m) (hr : 0 < r) (short : GridHosts.inputBlockWidth r (k+1) axes d ≤ link)
    (gpos : 0<(params).report.gadgets) (fits : ∀ z : e.Entry,(num (Sum.inl z))≤(params).report.gadgets-1)
    {cost breadth exponent steps : ℕ}
    (scale : SignedReceivedScale fifth fourth (params).report.countWidth (params).report.gadgets charge
      (max (tableLimit e) (max 8 seedCap)) mark (cost*(logWidth r (k+1)+1)^exponent))
    (scheduled : PrivateCellBudgetAt 3076 (tableLimit e) (breadth+10) (steps+1) prRows cost exponent (k+1) r)
    (idBound : ((params).report.gadgets-1).size+1≤breadth*(logWidth r (k+1)+1)^steps)
    (wordEq : (params).report.countWidth=b.physical.word (k+1))
    (raw : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) (q : Hist)
    (v : {v : (Bq q).Route cube.width × (Bq q).Bank // (Bq q).Guard (banks raw) v})
    (same : X.UsesRows ((selectedCells q) (banks raw) v.val (Bq q).owner))
    (pubFrame : ∀ (ok : ∀ u c,c∈X.assigned u → c.Passing (b.physical.word (k+1)) (k+1)) cc t,
      frame=((X.team (DiagonalTallyCellReports.canonicalReports X.assigned ok) cc t).pub 0).val)
    (installed : SignedTaskArena.Layout) (layoutEq : installed=theTask)

set_option hygiene true

local_atom "completionAt" =>
  @signedSubstantiatedAtWidth D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work plan cube φ ord qchar common
  chart p fit order W position ns ne np sites edges ports table words good seeds free count hp α ξ calibrated
  lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body extra phase deg Q
  scaleA scaleB scaleJ scales b room batchEq stateEq teamsEq alpha fraction fields startCap cover small bound
  time reserve groups capacity gen digits X hdr startup arenaBase profileBits frame origin digitsEq hm hr short
  gpos fits cost breadth exponent steps scale scheduled idBound wordEq raw q v same pubFrame installed layoutEq

/-- The genuine subtotal run at these reports produces an original protected
completion with the recovered per-team rows and all monomial column sums. -/
def SubstantiatedRequest : Prop := type_of% (completionAt)

include room batchEq stateEq teamsEq alpha fraction fields startCap cover small bound time digitsEq hm hr short gpos
  fits cost breadth exponent steps scale scheduled idBound wordEq layoutEq in
/-- Apply the calibrated completion theorem after choosing its candidate,
native header, report assignment, and installed reader layout. -/
theorem substantiatedRequest :
    @SubstantiatedRequest D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work plan cube φ ord qchar common
  chart p fit order W position ns ne np sites edges ports table words good seeds free count hp α ξ calibrated
  lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body extra phase deg Q
  scaleA scaleB scaleJ scales b reserve groups capacity gen digits X hdr startup arenaBase profileBits frame
  origin raw q v same pubFrame installed :=
  completionAt

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedSubstantiatedSourceFacts.lean
section

/-! # Completing an original source with its joint row and frame certificate -/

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
-- These local notations are also used in later section-variable types.
set_option hygiene false
set_option Elab.async false
set_option maxHeartbeats 2400000
attribute [local irreducible] Nat.clog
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
local notation3 (prettyPrint := false) "pins" => (pairedTableParameters (k+1) s+2)*pin
local notation3 (prettyPrint := false) "scalarIDs" => e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "code" => (ParseTable.numberedLabelEquiv ord k s).toEmbedding.trans Fin.valEmbedding
local notation3 (prettyPrint := false) "num" => (Fintype.equivFin (scalarIDs)).toEmbedding.trans Fin.valEmbedding
local notation3 (prettyPrint := false) "axes" => Fintype.card (Cube D)
local notation3 (prettyPrint := false) "tiles" => GridHosts.tileCount axes d
local notation3 (prettyPrint := false) "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d order position copies).Tables K)
local notation3 (prettyPrint := false) "M" => plan.compiled.machine
local notation3 (prettyPrint := false) "mass" => initialMass (D:=D) (k+1) r d copies header
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := 60*logWidth r (k+1)) (boundaryBudget S mass)
variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
local notation3 (prettyPrint := false) "Hist" => (packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).Index
variable (hp : (fieldSewParams (SewnTape.wiring p fit free ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d).Valid)
    (α ξ : ℝ) (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)
    (reportArena : RoutingISA.CubeArena.Layout) (dirs : RoutingISA.SignedTaskArena.GeometryDirectories)
    (bundles marked expBits reportWord headerSize body : ℕ)
local notation3 (prettyPrint := false) "params" => RoutingISA.SignedTaskArena.physicalParameters reportArena dirs
  (k+1) bundles marked (pairedTableParameters (k+1) s) expBits (Fintype.card (scalarIDs)) reportWord headerSize body
local notation3 (prettyPrint := false) "gap" => (params).privateGap

attribute [local instance] selectedBatchFinite

local notation3 (prettyPrint := false) "banks" => canonicalBank (G := G₁) hp.block (GridHosts.gridRoom G₁ Fintype.card_pos)
local notation3 (prettyPrint := false) "dir" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count Sum.inl num hp


open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CellMacro.Generator TeamContraction.JointHeader TeamContraction.ProcessorSlots
open BorderVNP.Epoch.Round

variable {extra phase deg Q scaleA scaleB scaleJ : ℕ} (scales : EpochScales S (cube.pred+1) extra)
    (b : JointSchedule.{0} scales (phase+1) deg Q scaleA scaleB scaleJ)
    (room : ReaderTallyInputsAt cube b (k+1)) (batchEq : r=stretch b.ρ (k+1)) (stateEq : s=stretch b.σ (k+1))
    (teamsEq : R=b.physical.teamsPred (k+1)) (alpha : α=scales.α) (fraction : ξ=(scales.τ:ℝ)/5)
    (fields : RecordData (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))
      d order position copies table words).pack.layout) {startCap : ℕ}
    (cover : (CoverScale.sites (Cube D) (d+1):ℝ) ≤ r*((k+1:ℕ):ℝ)^(9/10:ℝ))
    (small : 1+startCap ≤ TeamScales.width (k+1) (1/2:ℝ))
    (bound : PhysicalEpochs.SiteCap (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))
      d order position copies table words).route fields true startCap) (time : T≤epochs scales.τ (k+1))
    {reserve groups capacity : ℕ}
    {gen : CellMacro.Generator.Fragment IO}
    {digits : ℕ}
    (X : UncheckedCandidate (cube.cubeID e) gen (k+1) (b.physical.word (k+1)) (R+1)
      (pairedTableParameters (k+1) s + Fintype.card (e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      digits)
    (hdr : PositiveFields reserve cube.pred groups capacity (R+1)
      (pairedTableParameters (k+1) s + Fintype.card (e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      digits)
    (startup : Fin (R+1) → StartupArena)

variable (arenaBase profileBits : ℕ) (frame origin : ℕ)
local notation3 (prettyPrint := false) "charge" => S.publicProgramFactor^T*initialMass (D:=D) (k+1) r d copies header
local notation3 (prettyPrint := false) "seedCap" => DeckGrid.seedBoxCapacity (k+1) r axes d (Fintype.card (DeckGrid.Direction axes))
local notation3 (prettyPrint := false) "mark" => signedMarkedLimit copies seedCap
  ((birthWordCoefficient e+8)*(Packing.BankCharges.bound e+1)*(S.populationFactor+2)) charge
local notation3 (prettyPrint := false) "prRows" => 16*(e.count+1)
local notation3 (prettyPrint := false) "fifth" => TeamScales.width (k+1) (1/5)
local notation3 (prettyPrint := false) "fourth" => TeamScales.width (k+1) (1/4)
local notation3 (prettyPrint := false) "Bq" q => dir q cube α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "selectedCells" q => signedAssignedCells plan p fit W position code sites edges ports table words good seeds
  free count Sum.inl num hp q cube α ξ calibrated lit hd number params arenaBase profileBits (fun _ => frame) (fun _ => origin)

open Packing.DeckGrid Packing.RoutingOutputs.NativeDemands
local notation3 (prettyPrint := false) "seedBlock" => GridHosts.inputBlockWidth r (k+1) axes d
local notation3 (prettyPrint := false) "desc" => seedDescriptionWidth (k+1) r axes d (header*logWidth r (k+1)) (BottomGridBank.bodyBudget seedCap)
local notation3 (prettyPrint := false) "deliveries" => freeDirectory R r ((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))
  link tiles seedBlock ((fan S)^T*tiles) desc
local notation3 (prettyPrint := false) "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "theTask" => SignedTaskArena.Layout.mk arena (cube.cubeID e) params

variable (digitsEq : digits=b.physical.tally (k+1))
    (hm : 0 < m) (hr : 0 < r) (short : GridHosts.inputBlockWidth r (k+1) axes d ≤ link)
    (gpos : 0<(params).report.gadgets) (fits : ∀ z : e.Entry,(num (Sum.inl z))≤(params).report.gadgets-1)
    {cost breadth exponent steps : ℕ}
    (scale : SignedReceivedScale fifth fourth (params).report.countWidth (params).report.gadgets charge
      (max (tableLimit e) (max 8 seedCap)) mark (cost*(logWidth r (k+1)+1)^exponent))
    (scheduled : PrivateCellBudgetAt 3076 (tableLimit e) (breadth+10) (steps+1) prRows cost exponent (k+1) r)
    (idBound : ((params).report.gadgets-1).size+1≤breadth*(logWidth r (k+1)+1)^steps)
    (wordEq : (params).report.countWidth=b.physical.word (k+1))
    (raw : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) (q : Hist)
    (v : {v : (Bq q).Route cube.width × (Bq q).Bank // (Bq q).Guard (banks raw) v})
    (facts : X.UsesRows ((selectedCells q) (banks raw) v.val (Bq q).owner) ∧
      ∀ (ok : ∀ u c,c∈X.assigned u → c.Passing (b.physical.word (k+1)) (k+1)) cc t,
      frame=((X.team (DiagonalTallyCellReports.canonicalReports X.assigned ok) cc t).pub 0).val)
    (installed : SignedTaskArena.Layout) (layoutEq : installed=theTask)

set_option hygiene true

include room batchEq stateEq teamsEq alpha fraction fields startCap cover small bound time digitsEq hm hr short gpos
  fits cost breadth exponent steps scale scheduled idBound wordEq layoutEq in
/-- Use the received rows and canonical reader frame of the same candidate
to obtain its protected native completion. -/
theorem substantiatedRequestWithSourceFacts :
    @SubstantiatedRequest D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work plan cube φ ord qchar common
  chart p fit order W position ns ne np sites edges ports table words good seeds free count hp α ξ calibrated
  lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body extra phase deg Q
  scaleA scaleB scaleJ scales b reserve groups capacity gen digits X hdr startup arenaBase profileBits frame
  origin raw q v facts.1 facts.2 installed :=
  @substantiatedRequest D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work plan cube φ ord qchar common
  chart p fit order W position ns ne np sites edges ports table words good seeds free count hp α ξ calibrated
  lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body extra phase deg Q
  scaleA scaleB scaleJ scales b room batchEq stateEq teamsEq alpha fraction fields startCap cover small bound
  time reserve groups capacity gen digits X hdr startup arenaBase profileBits frame origin digitsEq hm hr short
  gpos fits cost breadth exponent steps scale scheduled idBound wordEq raw q v facts.1 facts.2 installed layoutEq

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedOriginalPrefixRuns.lean
section

/-! # Native prefix runs of the candidate selected by the original issued cells -/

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
set_option Elab.async false
set_option maxHeartbeats 2400000
attribute [local irreducible] Nat.clog
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K F : Type} [Field K] [Field F] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pin link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work) (cube : FixedCube F)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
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
local_atom "Hist" => (packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).Index
variable (hp : (fieldSewParams (SewnTape.wiring p fit free ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d).Valid)
    (α ξ : ℝ) (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)
    (reportArena : RoutingISA.CubeArena.Layout) (dirs : RoutingISA.SignedTaskArena.GeometryDirectories)
    (bundles marked expBits reportWord headerSize body : ℕ)
local_atom "params" => RoutingISA.SignedTaskArena.physicalParameters reportArena dirs
  (k+1) bundles marked (pairedTableParameters (k+1) s) expBits (Fintype.card (scalarIDs)) reportWord headerSize body
local_atom "gap" => (params).privateGap

attribute [local instance] selectedBatchFinite

local_atom "banks" => canonicalBank (G := G₁) hp.block (GridHosts.gridRoom G₁ Fintype.card_pos)
local_atom "dir" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count Sum.inl num hp
local_atom "put" => (Sum.inr : TableEntry cube.pred cube.b cube.h cube.copies cube.width → scalarIDs)



open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CellMacro.Generator TeamContraction.JointHeader TeamContraction.ProcessorSlots
open BorderVNP.Epoch.Round

open BorderVNP.Cube.Physical BorderVNP.Cube.Physical.NativeLedger RoutingISA.CellDispatch
open RoutingISA.CompactMachine DiagonalTallyCellReports Packing.DeckGrid Packing.RoutingOutputs.NativeDemands

variable (arenaBase profileBits frame origin : ℕ)
local_atom "Raw" => Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool
local_atom "dim" => pairedTableParameters (k+1) s + Fintype.card (scalarIDs)
local_atom "dirsOf" => fun h : Hist => dir h cube α ξ calibrated lit hd number gap
local_atom "packets" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap
local_atom "labels" => ParseTable.numberedLabelEquiv ord k s
local_atom "scalars" => Fintype.equivFin (scalarIDs)
local_atom "gid" => (scalars) ∘ put
local_atom "seedCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local_atom "seedBlock" => GridHosts.inputBlockWidth r (k+1) axes d
local_atom "desc" => seedDescriptionWidth (k+1) r axes d (header*logWidth r (k+1)) (BottomGridBank.bodyBudget seedCap)
local_atom "deliveries" => freeDirectory R r ((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))
  link tiles seedBlock ((fan S)^T*tiles) desc
local_atom "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local_atom "theTask" => SignedTaskArena.Layout.mk arena (cube.cubeID e) params
local_atom "control" =>
  RoutingOutputs.controlsBase origin (arena).cables cells (deliveries).entries ((R+1)*tiles)
local_atom "networks" => EnrichedTape.network («pins» := pins) p fit position free count M leaf rfl
local_atom "receipt" => plan.signedReceivedRows p fit W position code sites edges ports table
  words good seeds free count (Sum.inl : e.Entry → scalarIDs) num hp
local_atom "rows" => fun (_ : Raw) (h : Hist) (v : ((dirsOf) h).Route cube.width) =>
  receipt h cube α ξ calibrated lit hd number params arenaBase profileBits (fun _ => frame) (fun _ => origin) (Subtype.val v)
/-- The team layout of the actual received report directory. -/
private abbrev issuedLayout {t c : ℕ} {L : Fin t → ReportLayout} (_ : ReceivedRows L c) := L
local_atom "shape" => fun i h v => issuedLayout (rows i h v)
local_atom "cellOwner" => fun h : Hist => ((dirsOf) h).owner
local_atom "original" => fun h : Hist => plan.signedCellBundles p fit W position code sites edges ports table
  words good seeds free count (Sum.inl : e.Entry → scalarIDs) num hp h cube α ξ calibrated lit hd number params arenaBase profileBits
local_atom "teamOf" => fun (h : Hist) (v : ((dirsOf) h).Route cube.width) (c : Fin ((dirsOf h).cells)) =>
  (dirsOf h).owners v.val.1 ((packets h).label c (chosen cube.b cube.width v.val.1))
local_atom "owns" => fun (_ : Raw) h v u j => plan.signedReceivedRows_owner p fit W position
  code sites edges ports table words good seeds free count (Sum.inl : e.Entry → scalarIDs) num hp h cube α ξ calibrated
  lit hd number params arenaBase profileBits (fun _ => frame) (fun _ => origin) v.val u j
local notation3 (prettyPrint := false) "fields(" digits ")" =>
  PreparedFields Raw Hist (Fin ((R+1)*dim*digits) → Bool) (fun h => (dirsOf h).Route cube.width)
    (CoreDirectory.Proposals dirsOf shape rows)
local notation3 (prettyPrint := false) "pathOf(" h "," v ")" =>
  rawPath (networks h) (dirsOf h).cell (dirsOf h).edgeID (dirsOf h).programs (dirsOf h).owners (v).1.val (v).2
local notation3 (prettyPrint := false) "nativeMap(" i "," h "," v ")" =>
  (rows i h (v).1).physicalReportEquiv (networks h) (dirsOf h).cell (dirsOf h).siteID (dirsOf h).edgeID
    (dirsOf h).portID (dirsOf h).programs (dirsOf h).owners (dirsOf h).slot (banks i) (cellOwner h)
    (original h) (v).1.val (v).2 (rows i h (v).1).cells (fun _ => rfl)

/-- Every original issued prefix uses its own physical report assignment. The
canonical reports of the resulting candidate return at those same prefixes
at all subtotal choices and on every processor. -/
noncomputable def signedReceivedPrefixRunsOfIssuedSource
    {X₀ : Type} {w digits reserve groups capacity : ℕ}
    (teams : X₀ → Fin (R+1) → PositiveTeam (cube.cubeID e) SparseExterior.driver (k+1) w)
    (prep : JointBeforeCells teams ≃ fields(digits))
    (base : fields(digits) → Fin (R+1) → ℕ)
    (ownerTable : ∀ (f : fields(digits)) t, let start := prep.symm f
      OwnerTable (teams start.1 t).pub ((teams start.1 t).postMemory (start.2 t))
        ⟨t.val,base f t,(dirsOf f.2.1).cells⟩ (PositiveTeam.ownerWord (teamOf f.2.1 f.2.2.1)))
    (issued : ∀ f,CoreDirectory.Issued dirsOf banks cellOwner original shape rows teams prep f)
    (i : Raw) (q : Hist) (v : (dirsOf q).Route cube.width × (dirsOf q).Bank)
    (hdr : PositiveFields reserve cube.pred groups capacity (R+1) dim digits)
    (startup : Fin (R+1) → StartupArena)
    (source : ∀ (src : CoreDirectory.Proposals dirsOf shape rows i q v.1) (cc : Fin ((R+1)*dim*digits) → Bool) t,
      let start := prep.symm ⟨i,q,v.1,cc,src⟩
      OriginalPrefixRun theTask hdr gid ((dirsOf q).owners v.1.val.1) (pathOf(q,v)) frame control (params).siteWidth
        (params).bodyCap startup (rows i q v.1) t (teams start.1 t) (start.2 t) src cc) :
    let A := (CoreDirectory.preparedRoutedRows dirsOf banks cellOwner original shape rows teams prep teamOf owns
      base ownerTable issued i q v).candidate
    let same := CoreDirectory.preparedRoutedRows_source dirsOf banks cellOwner original shape rows teams prep teamOf owns
      base ownerTable issued i q v
    ∀ pubFrame : ∀ (ok : ∀ u c,c∈A.assigned u → c.Passing w (k+1)) cc t,
      frame=((A.team (canonicalReports A.assigned ok) cc t).pub 0).val,
    plan.signedReceivedPrefixRuns p fit W position params labels scalars sites edges ports table words good seeds
      free count Sum.inl hp q cube α ξ calibrated lit hd number arenaBase profileBits frame origin (banks i)
      v.1 v.2 A hdr same.1 same.2 startup gid pubFrame := by
  intro A same pubFrame
  let work := OriginalPrefixRun (gen:=SparseExterior.driver) (n:=k+1) (w:=w) theTask hdr gid
    ((dirsOf q).owners v.1.val.1) (pathOf(q,v)) frame control (params).siteWidth (params).bodyCap startup (rows i q v.1)
  have lifted := CoreDirectory.preparedRoutedRows_originalRuns dirsOf banks cellOwner original shape rows teams prep
    teamOf owns base ownerTable issued i q v same.1 same.2 work source
  exact prefixRunsOfOriginalReturns theTask hdr gid ((dirsOf q).owners v.1.val.1) (pathOf(q,v)) frame control
    (params).siteWidth (params).bodyCap startup (rows i q v.1) A
    (fun r => (nativeMap(i,q,v)).symm (reportsOfSameRows same.1 same.2 r)) lifted pubFrame

local notation3 (prettyPrint := false) "rowsAt(" fs ")" =>
  fun (_ : Raw) (h : Hist) (v : ((dirsOf) h).Route cube.width) => receipt h cube α ξ calibrated lit hd number
    params arenaBase profileBits fs (fun _ => origin) (Subtype.val v)
local notation3 (prettyPrint := false) "shapeAt(" fs ")" => fun i h v => issuedLayout (rowsAt(fs) i h v)
local notation3 (prettyPrint := false) "fieldsAt(" fs "," digits ")" =>
  PreparedFields Raw Hist (Fin ((R+1)*dim*digits) → Bool) (fun h => (dirsOf h).Route cube.width)
    (CoreDirectory.Proposals dirsOf (shapeAt(fs)) (rowsAt(fs)))
local notation3 (prettyPrint := false) "ownsAt(" fs ")" =>
  fun (_ : Raw) h v u j => plan.signedReceivedRows_owner p fit W position code sites edges ports table words
    good seeds free count (Sum.inl : e.Entry → scalarIDs) num hp h cube α ξ calibrated lit hd number params
    arenaBase profileBits fs (fun _ => origin) v.val u j
local notation3 (prettyPrint := false) "proposalAt(" fs "," i "," h "," v ")" =>
  CoreDirectory.Proposals dirsOf (shapeAt(fs)) (rowsAt(fs)) i h v
local notation3 (prettyPrint := false) "staticCells(" i "," h "," v ")" =>
  signedAssignedCells plan p fit W position code sites edges ports table words good seeds free count Sum.inl num hp
    h cube α ξ calibrated lit hd number params arenaBase profileBits (fun _ => frame) (fun _ => origin)
    (banks i) v (dirsOf h).owner

/-- The original prepared inverse already carries the ordered guarded cells.
Their complete layout and report directory agree with the common-frame source,
before any local finishing evidence is required. -/
theorem signedIssuedUsesRowsOfPhysicalFrames
    {X₀ : Type} {w digits : ℕ}
    (physicalFrames : Fin (R+1) → ℕ) (alignment : physicalFrames=fun _ => frame)
    (teams : X₀ → Fin (R+1) → PositiveTeam (cube.cubeID e) SparseExterior.driver (k+1) w)
    (prep : JointBeforeCells teams ≃ fieldsAt(physicalFrames,digits))
    (base : fieldsAt(physicalFrames,digits) → Fin (R+1) → ℕ)
    (ownerTable : ∀ (f : fieldsAt(physicalFrames,digits)) t, let start := prep.symm f
      OwnerTable (teams start.1 t).pub ((teams start.1 t).postMemory (start.2 t))
        ⟨t.val,base f t,(dirsOf f.2.1).cells⟩ (PositiveTeam.ownerWord (teamOf f.2.1 f.2.2.1)))
    (issued : ∀ f,CoreDirectory.Issued dirsOf banks cellOwner original (shapeAt(physicalFrames))
      (rowsAt(physicalFrames)) teams prep f)
    (i : Raw) (q : Hist) (v : (dirsOf q).Route cube.width × (dirsOf q).Bank) :
    let A := (CoreDirectory.preparedRoutedRows dirsOf banks cellOwner original (shapeAt(physicalFrames))
      (rowsAt(physicalFrames)) teams prep teamOf (ownsAt(physicalFrames)) base ownerTable issued i q v).candidate
    A.UsesRows (staticCells(i,q,v)) := by
  subst physicalFrames
  exact CoreDirectory.preparedRoutedRows_source dirsOf banks cellOwner original shape rows teams prep teamOf owns
    base ownerTable issued i q v

/-- The native team frames of the issued execution all read the common
control base. Rewriting this one family carries each physical proposal to
the common chart while the prefix itself still comes from the original
inverse preparation on the unreindexed reports. -/
noncomputable def signedReceivedPrefixRunsOfPhysicalFrames
    {X₀ : Type} {w digits reserve groups capacity : ℕ}
    (physicalFrames : Fin (R+1) → ℕ) (alignment : physicalFrames=fun _ => frame)
    (teams : X₀ → Fin (R+1) → PositiveTeam (cube.cubeID e) SparseExterior.driver (k+1) w)
    (prep : JointBeforeCells teams ≃ fieldsAt(physicalFrames,digits))
    (base : fieldsAt(physicalFrames,digits) → Fin (R+1) → ℕ)
    (ownerTable : ∀ (f : fieldsAt(physicalFrames,digits)) t, let start := prep.symm f
      OwnerTable (teams start.1 t).pub ((teams start.1 t).postMemory (start.2 t))
        ⟨t.val,base f t,(dirsOf f.2.1).cells⟩ (PositiveTeam.ownerWord (teamOf f.2.1 f.2.2.1)))
    (issued : ∀ f,CoreDirectory.Issued dirsOf banks cellOwner original (shapeAt(physicalFrames))
      (rowsAt(physicalFrames)) teams prep f)
    (i : Raw) (q : Hist) (v : (dirsOf q).Route cube.width × (dirsOf q).Bank)
    (hdr : PositiveFields reserve cube.pred groups capacity (R+1) dim digits)
    (startup : Fin (R+1) → StartupArena)
    (source : ∀ (src : proposalAt(physicalFrames,i,q,v.1)) (cc : Fin ((R+1)*dim*digits) → Bool) t,
      let start := prep.symm ⟨i,q,v.1,cc,src⟩
      let tape := cast (congrArg (fun fs => proposalAt(fs,i,q,v.1)) alignment) src
      OriginalPrefixRun theTask hdr gid ((dirsOf q).owners v.1.val.1) (pathOf(q,v)) frame control (params).siteWidth
        (params).bodyCap startup (rows i q v.1) t (teams start.1 t) (start.2 t) tape cc) :
    let A := (CoreDirectory.preparedRoutedRows dirsOf banks cellOwner original (shapeAt(physicalFrames))
      (rowsAt(physicalFrames)) teams prep teamOf (ownsAt(physicalFrames)) base ownerTable issued i q v).candidate
    ∀ (same : A.UsesRows (staticCells(i,q,v))) (pubFrame : ∀ (ok : ∀ u c,c∈A.assigned u → c.Passing w (k+1)) cc t,
      frame=((A.team (canonicalReports A.assigned ok) cc t).pub 0).val),
    plan.signedReceivedPrefixRuns p fit W position params labels scalars sites edges ports table words good seeds
      free count Sum.inl hp q cube α ξ calibrated lit hd number arenaBase profileBits frame origin (banks i)
      v.1 v.2 A hdr same.1 same.2 startup gid pubFrame := by
  subst physicalFrames
  intro A same pubFrame
  exact plan.signedReceivedPrefixRunsOfIssuedSource cube ord p fit W position sites edges ports table words
    good seeds free count hp α ξ calibrated lit hd number reportArena dirs bundles marked expBits reportWord
    headerSize body arenaBase profileBits frame origin teams prep base ownerTable issued i q v hdr startup source pubFrame

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedIssuedFrame.lean
section

/-! # The public frame of every issued source prefix -/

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
set_option Elab.async false
set_option maxHeartbeats 2400000
attribute [local irreducible] Nat.clog
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K F : Type} [Field K] [Field F] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pin link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work) (cube : FixedCube F)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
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
local_atom "Hist" => (packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).Index
variable (hp : (fieldSewParams (SewnTape.wiring p fit free ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d).Valid)
    (α ξ : ℝ) (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)
    (reportArena : RoutingISA.CubeArena.Layout) (dirs : RoutingISA.SignedTaskArena.GeometryDirectories)
    (bundles marked expBits reportWord headerSize body : ℕ)
local_atom "params" => RoutingISA.SignedTaskArena.physicalParameters reportArena dirs
  (k+1) bundles marked (pairedTableParameters (k+1) s) expBits (Fintype.card (scalarIDs)) reportWord headerSize body
local_atom "gap" => (params).privateGap

attribute [local instance] selectedBatchFinite

local_atom "banks" => canonicalBank (G := G₁) hp.block (GridHosts.gridRoom G₁ Fintype.card_pos)
local_atom "dir" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count Sum.inl num hp
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CellMacro.Generator TeamContraction.JointHeader TeamContraction.ProcessorSlots
open BorderVNP.Epoch.Round

open BorderVNP.Cube.Physical BorderVNP.Cube.Physical.NativeLedger RoutingISA.CellDispatch
open RoutingISA.CompactMachine DiagonalTallyCellReports Packing.DeckGrid Packing.RoutingOutputs.NativeDemands

variable (arenaBase profileBits frame origin : ℕ)
local_atom "Raw" => Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool
local_atom "dim" => pairedTableParameters (k+1) s + Fintype.card (scalarIDs)
local_atom "dirsOf" => fun h : Hist => dir h cube α ξ calibrated lit hd number gap
local_atom "packets" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap
local_atom "receipt" => plan.signedReceivedRows p fit W position code sites edges ports table
  words good seeds free count (Sum.inl : e.Entry → scalarIDs) num hp
/-- The team layout of the actual received report directory. -/
private abbrev frameLayout {t c : ℕ} {L : Fin t → ReportLayout} (_ : ReceivedRows L c) := L
local_atom "cellOwner" => fun h : Hist => ((dirsOf) h).owner
local_atom "original" => fun h : Hist => plan.signedCellBundles p fit W position code sites edges ports table
  words good seeds free count (Sum.inl : e.Entry → scalarIDs) num hp h cube α ξ calibrated lit hd number params arenaBase profileBits
local_atom "teamOf" => fun (h : Hist) (v : ((dirsOf) h).Route cube.width) (c : Fin ((dirsOf h).cells)) =>
  (dirsOf h).owners v.val.1 ((packets h).label c (chosen cube.b cube.width v.val.1))
local notation3 (prettyPrint := false) "rowsAt(" fs ")" =>
  fun (_ : Raw) (h : Hist) (v : ((dirsOf) h).Route cube.width) => receipt h cube α ξ calibrated lit hd number
    params arenaBase profileBits fs (fun _ => origin) (Subtype.val v)
local notation3 (prettyPrint := false) "shapeAt(" fs ")" => fun i h v => frameLayout (rowsAt(fs) i h v)
local notation3 (prettyPrint := false) "fieldsAt(" fs "," digits ")" =>
  PreparedFields Raw Hist (Fin ((R+1)*dim*digits) → Bool) (fun h => (dirsOf h).Route cube.width)
    (CoreDirectory.Proposals dirsOf (shapeAt(fs)) (rowsAt(fs)))
local notation3 (prettyPrint := false) "ownsAt(" fs ")" =>
  fun (_ : Raw) h v u j => plan.signedReceivedRows_owner p fit W position code sites edges ports table words
    good seeds free count (Sum.inl : e.Entry → scalarIDs) num hp h cube α ξ calibrated lit hd number params
    arenaBase profileBits fs (fun _ => origin) v.val u j

local notation3 (prettyPrint := false) "staticCells(" i "," h "," v ")" =>
  signedAssignedCells plan p fit W position code sites edges ports table words good seeds free count Sum.inl num hp
    h cube α ξ calibrated lit hd number params arenaBase profileBits (fun _ => frame) (fun _ => origin)
    (banks i) v (dirsOf h).owner

/-- The issued candidate reads its family's common public frame on every
returned report and subtotal at the original prepared exterior. -/
theorem signedIssuedFrameOfPhysicalFrames
    {X₀ : Type} {w digits : ℕ}
    (physicalFrames : Fin (R+1) → ℕ)
    (teams : X₀ → Fin (R+1) → PositiveTeam (cube.cubeID e) SparseExterior.driver (k+1) w)
    (prep : JointBeforeCells teams ≃ fieldsAt(physicalFrames,digits))
    (base : fieldsAt(physicalFrames,digits) → Fin (R+1) → ℕ)
    (ownerTable : ∀ (f : fieldsAt(physicalFrames,digits)) t, let start := prep.symm f
      OwnerTable (teams start.1 t).pub ((teams start.1 t).postMemory (start.2 t))
        ⟨t.val,base f t,(dirsOf f.2.1).cells⟩ (PositiveTeam.ownerWord (teamOf f.2.1 f.2.2.1)))
    (issued : ∀ f,CoreDirectory.Issued dirsOf banks cellOwner original (shapeAt(physicalFrames))
      (rowsAt(physicalFrames)) teams prep f)
    (i : Raw) (q : Hist) (v : (dirsOf q).Route cube.width × (dirsOf q).Bank)
    (stable : ∀ x u,((teams x u).pub 0).val=frame) :
    let A := (CoreDirectory.preparedRoutedRows dirsOf banks cellOwner original (shapeAt(physicalFrames))
      (rowsAt(physicalFrames)) teams prep teamOf (ownsAt(physicalFrames)) base ownerTable issued i q v).candidate
    ∀ (rr : NativeReports A.assigned) (cc : Fin ((R+1)*dim*digits) → Bool) (u : Fin (R+1)),
      frame=((A.team rr cc u).pub 0).val :=
  CoreDirectory.preparedRoutedRows_frame dirsOf banks cellOwner original (shapeAt(physicalFrames))
    (rowsAt(physicalFrames)) teams prep teamOf (ownsAt(physicalFrames)) base ownerTable issued i q v frame stable

/-- Canonical passing reports carry the same original frame at every subtotal. -/
theorem signedIssuedCanonicalFrameOfPhysicalFrames
    {X₀ : Type} {w digits : ℕ}
    (physicalFrames : Fin (R+1) → ℕ)
    (teams : X₀ → Fin (R+1) → PositiveTeam (cube.cubeID e) SparseExterior.driver (k+1) w)
    (prep : JointBeforeCells teams ≃ fieldsAt(physicalFrames,digits))
    (base : fieldsAt(physicalFrames,digits) → Fin (R+1) → ℕ)
    (ownerTable : ∀ (f : fieldsAt(physicalFrames,digits)) t, let start := prep.symm f
      OwnerTable (teams start.1 t).pub ((teams start.1 t).postMemory (start.2 t))
        ⟨t.val,base f t,(dirsOf f.2.1).cells⟩ (PositiveTeam.ownerWord (teamOf f.2.1 f.2.2.1)))
    (issued : ∀ f,CoreDirectory.Issued dirsOf banks cellOwner original (shapeAt(physicalFrames))
      (rowsAt(physicalFrames)) teams prep f)
    (i : Raw) (q : Hist) (v : (dirsOf q).Route cube.width × (dirsOf q).Bank)
    (stable : ∀ x u,((teams x u).pub 0).val=frame) :
    let A := (CoreDirectory.preparedRoutedRows dirsOf banks cellOwner original (shapeAt(physicalFrames))
      (rowsAt(physicalFrames)) teams prep teamOf (ownsAt(physicalFrames)) base ownerTable issued i q v).candidate
    ∀ (ok : ∀ u c,c∈A.assigned u → c.Passing w (k+1)) cc t,
      frame=((A.team (canonicalReports A.assigned ok) cc t).pub 0).val := by
  intro A ok cc t
  exact CoreDirectory.preparedRoutedRows_frame dirsOf banks cellOwner original (shapeAt(physicalFrames))
    (rowsAt(physicalFrames)) teams prep teamOf (ownsAt(physicalFrames)) base ownerTable issued i q v
    frame stable (canonicalReports A.assigned ok) cc t

/-- The same issued candidate has the selected ordered cells and the original
public frame on every canonical passing report. -/
theorem signedIssuedRowsAndFrameOfPhysicalFrames
    {X₀ : Type} {w digits : ℕ}
    (physicalFrames : Fin (R+1) → ℕ) (alignment : physicalFrames=fun _ => frame)
    (teams : X₀ → Fin (R+1) → PositiveTeam (cube.cubeID e) SparseExterior.driver (k+1) w)
    (prep : JointBeforeCells teams ≃ fieldsAt(physicalFrames,digits))
    (base : fieldsAt(physicalFrames,digits) → Fin (R+1) → ℕ)
    (ownerTable : ∀ (f : fieldsAt(physicalFrames,digits)) t, let start := prep.symm f
      OwnerTable (teams start.1 t).pub ((teams start.1 t).postMemory (start.2 t))
        ⟨t.val,base f t,(dirsOf f.2.1).cells⟩ (PositiveTeam.ownerWord (teamOf f.2.1 f.2.2.1)))
    (issued : ∀ f,CoreDirectory.Issued dirsOf banks cellOwner original (shapeAt(physicalFrames))
      (rowsAt(physicalFrames)) teams prep f)
    (i : Raw) (q : Hist) (v : (dirsOf q).Route cube.width × (dirsOf q).Bank)
    (stable : ∀ x u,((teams x u).pub 0).val=frame) :
    let A := (CoreDirectory.preparedRoutedRows dirsOf banks cellOwner original (shapeAt(physicalFrames))
      (rowsAt(physicalFrames)) teams prep teamOf (ownsAt(physicalFrames)) base ownerTable issued i q v).candidate
    A.UsesRows (staticCells(i,q,v)) ∧ ∀ (ok : ∀ u c,c∈A.assigned u → c.Passing w (k+1)) cc t,
      frame=((A.team (canonicalReports A.assigned ok) cc t).pub 0).val :=
  ⟨plan.signedIssuedUsesRowsOfPhysicalFrames cube ord p fit W position sites edges ports table words good
    seeds free count hp α ξ calibrated lit hd number reportArena dirs bundles marked expBits reportWord
    headerSize body arenaBase profileBits frame origin physicalFrames alignment teams prep base ownerTable issued i q v,
   plan.signedIssuedCanonicalFrameOfPhysicalFrames cube ord p fit W position sites edges ports table words good
    seeds free count hp α ξ calibrated lit hd number reportArena dirs bundles marked expBits reportWord
    headerSize body arenaBase profileBits frame origin physicalFrames teams prep base ownerTable issued i q v stable⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end
