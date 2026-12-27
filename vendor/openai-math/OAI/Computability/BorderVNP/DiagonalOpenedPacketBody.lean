-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.DiagonalSelectedIssuedFrame
import OAI.Computability.BorderVNP.DiagonalEmittedReportFrame
import OAI.Computability.BorderVNP.DiagonalReturnedVisitTail
import OAI.Computability.BorderVNP.DiagonalCalendarPairCapacity
import OAI.Computability.BorderVNP.DiagonalOriginalOwnedLow
import OAI.Computability.BorderVNP.DiagonalSupportedReaderClock
import OAI.Computability.BorderVNP.PackedNativeDemandDestination
import OAI.Computability.BorderVNP.DiagonalRoutedHostAtPacket
import OAI.Computability.BorderVNP.DiagonalSignedRetainedPacket

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalSelectedPhysicalRunRequest.lean
section

/-! # The types left after fixing the physical source of the signed evaluator -/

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
variable {X₀ : Type} {w digits reserve groups capacity : ℕ}
    (physicalFrames : Fin (R+1) → ℕ) (alignment : physicalFrames=fun _ => frame)
    (teams : X₀ → Fin (R+1) → PositiveTeam (cube.cubeID e) SparseExterior.driver (k+1) w)

local_atom "rawRequestAt" =>
  @signedReceivedPrefixRunsOfPhysicalFrames D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work
  plan cube ord p fit order W position ns ne np sites edges ports table words good seeds free count hp
  α ξ calibrated lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body
  arenaBase profileBits frame origin X₀ w digits reserve groups capacity physicalFrames alignment teams

/-- After the site data are fixed, its pointwise raw run constructor has
this residual type. The native header capacity is supplied by the history. -/
noncomputable def PhysicalRunRequest : Type _ := type_of% (rawRequestAt)

/-- The actual constructor on the specified positive family and physical frames. -/
noncomputable def physicalRunRequest :
    @PhysicalRunRequest D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work
  plan cube ord p fit order W position ns ne np sites edges ports table words good seeds free count hp
  α ξ calibrated lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body
  arenaBase profileBits frame origin X₀ w digits reserve groups capacity physicalFrames alignment teams :=
  rawRequestAt

local_atom "frameFactsAt" =>
  @signedIssuedRowsAndFrameOfPhysicalFrames D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work
  plan cube ord p fit order W position ns ne np sites edges ports table words good seeds free count hp
  α ξ calibrated lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body
  arenaBase profileBits frame origin X₀ w digits physicalFrames alignment teams

/-- Original report assignments and public words have both required identities
at each prepared candidate on the specified physical family. -/
noncomputable def IssuedRowsFrameFormula : Prop := type_of% (frameFactsAt)

include alignment in
/-- Return the two actual observations on the same prepared route. -/
theorem issuedRowsFrameProof :
    @IssuedRowsFrameFormula D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work
  plan cube ord p fit order W position ns ne np sites edges ports table words good seeds free count hp
  α ξ calibrated lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body
  arenaBase profileBits frame origin X₀ w digits physicalFrames teams :=
  frameFactsAt

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedRunWithSourceFacts.lean
section

/-! # The raw run and source identities on the same prepared route -/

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
variable {X₀ : Type} {w digits reserve groups capacity : ℕ}
    (physicalFrames : Fin (R+1) → ℕ) (alignment : physicalFrames=fun _ => frame)
    (teams : X₀ → Fin (R+1) → PositiveTeam (cube.cubeID e) SparseExterior.driver (k+1) w)

variable {plan cube ord p fit W position sites edges ports table words good seeds free count hp α ξ calibrated
  lit hd number reportArena dirs bundles marked expBits reportWord headerSize body arenaBase profileBits frame origin
  physicalFrames alignment teams}

local_atom "runRequest" =>
  @PhysicalRunRequest D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work
  plan cube ord p fit order W position ns ne np sites edges ports table words good seeds free count hp
  α ξ calibrated lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body
  arenaBase profileBits frame origin X₀ w digits reserve groups capacity physicalFrames alignment teams
local_atom "knownRows" =>
  @IssuedRowsFrameFormula D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work
  plan cube ord p fit order W position ns ne np sites edges ports table words good seeds free count hp
  α ξ calibrated lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body
  arenaBase profileBits frame origin X₀ w digits physicalFrames teams
local_atom "nativeRequest" =>
  @physicalRunRequest D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work
  plan cube ord p fit order W position ns ne np sites edges ports table words good seeds free count hp
  α ξ calibrated lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body
  arenaBase profileBits frame origin X₀ w digits reserve groups capacity physicalFrames alignment teams
local_atom "nativeFacts" =>
  @issuedRowsFrameProof D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work
  plan cube ord p fit order W position ns ne np sites edges ports table words good seeds free count hp
  α ξ calibrated lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body
  arenaBase profileBits frame origin X₀ w digits physicalFrames alignment teams

private noncomputable def applyKnownSource (runner : runRequest) (facts : knownRows)
    (stable : ∀ x u, ((teams x u).pub 0).val = frame) :=
  fun prep base ownerTable issued i q v hdr startup source =>
    let known := facts prep base ownerTable issued i q v stable
    runner prep base ownerTable issued i q v hdr startup source known.1 known.2

/-- The remaining source on a prepared route has one width and one owner
table. Its visible words and the canonical report refer to the same team. -/
noncomputable def SourceBackedRuns (stable : ∀ x u, ((teams x u).pub 0).val = frame) : Type _ :=
  type_of% (applyKnownSource nativeRequest nativeFacts stable)

/-- Attach already proved source-row and public-frame facts to the raw source.
The owner table and issued assignment are supplied only once. -/
noncomputable def PhysicalRunRequest.withSourceFacts (runner : runRequest) (facts : knownRows)
    (stable : ∀ x u, ((teams x u).pub 0).val = frame) :
    @SourceBackedRuns D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work
  plan cube ord p fit order W position ns ne np sites edges ports table words good seeds free count hp
  α ξ calibrated lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body
  arenaBase profileBits frame origin X₀ w digits reserve groups capacity physicalFrames alignment teams stable :=
  applyKnownSource runner facts stable

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedPreparedSourceRequest.lean
section

/-! # Original run requests after fixing the prepared inverse -/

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
variable {X₀ : Type} {w digits reserve groups capacity : ℕ}
    {physicalFrames : Fin (R+1) → ℕ} {alignment : physicalFrames=fun _ => frame}
    {teams : X₀ → Fin (R+1) → PositiveTeam (cube.cubeID e) SparseExterior.driver (k+1) w}
    {stable : ∀ x u, ((teams x u).pub 0).val = frame}
variable {plan cube ord p fit W position sites edges ports table words good seeds free count hp α ξ calibrated
  lit hd number reportArena dirs bundles marked expBits reportWord headerSize body arenaBase profileBits frame origin}

local_atom "completeSourceType" =>
  @SourceBackedRuns D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work
  plan cube ord p fit order W position ns ne np sites edges ports table words good seeds free count hp
  α ξ calibrated lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body
  arenaBase profileBits frame origin X₀ w digits reserve groups capacity physicalFrames alignment teams stable
local_atom "rawSourceCode" =>
  @physicalRunRequest D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work
  plan cube ord p fit order W position ns ne np sites edges ports table words good seeds free count hp
  α ξ calibrated lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body
  arenaBase profileBits frame origin X₀ w digits reserve groups capacity physicalFrames alignment teams
local_atom "sourceFacts" =>
  @issuedRowsFrameProof D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work
  plan cube ord p fit order W position ns ne np sites edges ports table words good seeds free count hp
  α ξ calibrated lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body
  arenaBase profileBits frame origin X₀ w digits physicalFrames alignment teams

/-- Once the original source inverse is supplied, the remaining report
constructor starts at the owner table for exactly this inverse. -/
noncomputable def PreparationRunRequest (prep : JointBeforeCells teams ≃ fieldsAt(physicalFrames,digits)) : Type _ :=
  type_of% ((PhysicalRunRequest.withSourceFacts rawSourceCode sourceFacts stable) prep)

/-- Fixing the prepared equivalence preserves it in all subsequent raw
report, arguments, and owner witnesses. -/
noncomputable def SourceBackedRuns.atPreparation (run : completeSourceType)
    (prep : JointBeforeCells teams ≃ fieldsAt(physicalFrames,digits)) :
    @PreparationRunRequest D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work
  plan cube ord p fit order W position ns ne np sites edges ports table words good seeds free count hp
  α ξ calibrated lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body
  arenaBase profileBits frame origin X₀ w digits reserve groups capacity physicalFrames alignment teams stable prep :=
  run prep

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarOriginalSourceFacts.lean
section

/-! # Issued rows and public frames on a fixed calendar source -/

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
local_atom "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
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
local_atom "params₁" => (selectedTask).p
local_atom "seeds₁" => fun t i z => ((ExternalSew.RowTrace.seedNumber S (d₁+1) t i) z).val

attribute [local irreducible] BorderVNP.Cube.Physical.NativeAssignments.CoreDirectory.preparedRoutedRows

set_option cleanup.letToHave false in
private noncomputable def sourceFactsData
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    {X₀ : Type} (teams : X₀ → Fin (R₁+1) →
      PositiveTeam (cube.cubeID paid) SparseExterior.driver (l+1) w₁) :=
  let bounds := cal.frozenSpliceBounds grid
  let leaf := (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ values x₁
  PLift.up <| @SeedPlan.issuedRowsFrameProof D «m» _ F K _ _ paid S
    R₁ r₁ (budget₁+6) ℓ₁ l d₁ extra₁ 64 w₁ ec₁ (w₁+1) size₁ copies₁ T₁ header Q
    plan₁ cube ord prog₁ (geo₁).fits order₁ W₁ position
    (Fintype.card (((W₁).routedFine position).Site)) (Fintype.card (((W₁).routedFine position).Edge))
    (Fintype.card (Fin r₁ × Fin (publicWidth tape₁))) sites₁ edges₁ ports₁ values
    ((geoSeed).eval x₁) leaf.property seeds₁ free₁ grid.count bounds.2.1 scales.α ξ₁
    bounds.1 (geo₁).literalSize bounds.2.2 (Fintype.card (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1)))
    number₁ (selectedTask).cube (params₁).sourceDirectories (params₁).report.bundles (params₁).report.marked
    (Nat.clog 2 (r₁*(2*l+1)+1)) w₁ (params₁).siteWidth (params₁).bodyCap arenaBase cap₁
    (initial₁).frame origin₁ X₀ w₁ w₁ (fun u => ((selectedSites).publicWords u 0).val)
    (cal.frozenSites_frames grid qpos position chart reader chargeFit) teams

/-- The issued candidate has the ordered original rows and the public frame
of its prepared processing team. Both facts refer to the same source report,
including the variable physical frame family. -/
theorem SignedCalendarAt.frozenOriginalFactsOnTeams
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    {X₀ : Type} (teams : X₀ → Fin (R₁+1) →
      PositiveTeam (cube.cubeID paid) SparseExterior.driver (l+1) w₁) :
    type_of% ((sourceFactsData cal grid qpos position chart reader chargeFit values teams).down) :=
  (sourceFactsData cal grid qpos position chart reader chargeFit values teams).down

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarOriginalRunConstructor.lean
section

/-! # Original signed-prefix runs at the deployed calendar parameters -/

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
local_atom "params₁" => (selectedTask).p
local_atom "seeds₁" => fun t i z => ((ExternalSew.RowTrace.seedNumber S (d₁+1) t i) z).val

attribute [local irreducible] BorderVNP.Cube.Physical.NativeAssignments.CoreDirectory.preparedRoutedRows

set_option cleanup.letToHave false in
/-- Specialize the run constructor at the deployed directory, public frame and
routed seed data. The candidate header determines the capacity on each call. -/
noncomputable def SignedCalendarAt.issuedNativeRawConstructor
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    {X₀ : Type} (teams : X₀ → Fin (R₁+1) →
      PositiveTeam (cube.cubeID paid) SparseExterior.driver (l+1) w₁)
    (capacity : ℕ) :=
  let bounds := cal.frozenSpliceBounds grid
  let leaf := (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ values x₁
  @SeedPlan.physicalRunRequest D «m» _ F K _ _ paid S
    R₁ r₁ (budget₁+6) ℓ₁ l d₁ extra₁ 64 w₁ ec₁ (w₁+1) size₁ copies₁ T₁ header Q
    plan₁ cube ord prog₁ (geo₁).fits order₁ W₁ position
    (Fintype.card (((W₁).routedFine position).Site)) (Fintype.card (((W₁).routedFine position).Edge))
    (Fintype.card (Fin r₁ × Fin (publicWidth tape₁))) sites₁ edges₁ ports₁ values
    ((geoSeed).eval x₁) leaf.property seeds₁ free₁ grid.count bounds.2.1 scales.α ξ₁
    bounds.1 (geo₁).literalSize bounds.2.2 (Fintype.card (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1)))
    number₁ (selectedTask).cube (params₁).sourceDirectories (params₁).report.bundles (params₁).report.marked
    (Nat.clog 2 (r₁*(2*l+1)+1)) w₁ (params₁).siteWidth (params₁).bodyCap arenaBase cap₁
    (initial₁).frame origin₁ X₀ w₁ w₁ cap₁ (BorderVNP.Cube.alphabet scales.α (l+1)) capacity (fun u => ((selectedSites).publicWords u 0).val)
    (cal.frozenSites_frames grid qpos position chart reader chargeFit) teams

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarOriginalTeamRuns.lean
section

/-! # Original report runs on a family of supported calendar teams -/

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
attribute [local irreducible] BorderVNP.Cube.Physical.NativeAssignments.CoreDirectory.preparedRoutedRows

set_option Elab.async false
set_option cleanup.letToHave false in
private noncomputable def sourceRequestsAtTeam
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    {X₀ : Type} (teams : X₀ → Fin (R₁+1) →
      PositiveTeam (cube.cubeID paid) SparseExterior.driver (l+1) w₁)
    (stable : ∀ x u, ((teams x u).pub 0).val = (initial₁).frame) : (A : Type 1) × A :=
  let called := cal.issuedNativeRawConstructor grid qpos position chart reader chargeFit values teams
  let sourceFacts := cal.frozenOriginalFactsOnTeams grid qpos position chart reader chargeFit values teams
  let prepared (capacity : ℕ) :=
    SeedPlan.PhysicalRunRequest.withSourceFacts (called capacity) sourceFacts stable
  let result := fun prep base ownerTable issued raw h v source =>
    prepared _ prep base ownerTable issued raw h v
      (cal.frozenOriginalHeader grid qpos position chart reader chargeFit values h v) (fun _ => initial₁)
      source
  ⟨_,result⟩

set_option cleanup.letToHave false in
/-- Original report visits become the actual local runs of the canonical
candidate. This statement separates the source and its public frame from the
particular boot which later supplies the supported team family. -/
noncomputable def SignedCalendarAt.issuedOriginalPrefixRunsOnTeams
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    {X₀ : Type} (teams : X₀ → Fin (R₁+1) →
      PositiveTeam (cube.cubeID paid) SparseExterior.driver (l+1) w₁)
    (stable : ∀ x u, ((teams x u).pub 0).val = (initial₁).frame) :=
  (sourceRequestsAtTeam cal grid qpos position chart reader chargeFit values teams stable).2

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarOriginalPrefixRuns.lean
section

/-! # Original prefix runs on the actual booted frozen-calendar column -/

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

/-- Retain the inferred type of the full source run together with its value.
The public team may later have a dependent continuation type. -/
private noncomputable def preparedRun
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    {X₀ : Type} (teams : X₀ → Fin (R₁+1) →
      PositiveTeam (cube.cubeID paid) SparseExterior.driver (l+1) w₁)
    (stable : ∀ x u, ((teams x u).pub 0).val = (initial₁).frame) :
    (A : Type 1) × A :=
  let run := cal.issuedOriginalPrefixRunsOnTeams grid qpos position chart reader chargeFit values teams stable
  ⟨_, run⟩

private noncomputable def originalTeamRunRequest
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    {Next X₀ : Type} (teams : Next → X₀ → Fin (R₁+1) →
      PositiveTeam (cube.cubeID paid) SparseExterior.driver (l+1) w₁)
    (stable : PositiveTeam.HasPublicFrame teams (initial₁).frame) :
    (next : Next) → (preparedRun cal grid qpos position chart reader chargeFit values
      (teams next) (stable next)).1 :=
  fun next => (preparedRun cal grid qpos position chart reader chargeFit values
    (teams next) (stable next)).2

set_option cleanup.letToHave false in
/-- The local report runs use exactly the public words of the chosen frozen
boot. The private run, ordered ownership and original route are those of the
given prepared source on that boot. -/
noncomputable def SignedCalendarAt.issuedOriginalPrefixRuns
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (j : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁)) :=
  let teams := cal.frozenPrefixTeams grid qpos position chart reader chargeFit j
  let stable := cal.frozenPrefixTeams_frame grid qpos position chart reader chargeFit j
  originalTeamRunRequest cal grid qpos position chart reader chargeFit values teams stable

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarSubstantiatedTeams.lean
section

/-! # Guarded completion for the issued teams at a fixed calendar frame -/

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
local_atom "params₁" => (selectedTask).p
local_atom "seeds₁" => fun t i z => ((ExternalSew.RowTrace.seedNumber S (d₁+1) t i) z).val

open CellMacro.Generator DiagonalTallyCellReports BorderVNP.Cube.Physical.NativeAssignments
attribute [local irreducible] CoreDirectory.preparedRoutedRows SeedPlan.SubstantiatedRequest

/-- Recover the particular candidate indexed by a proof about its issued rows. -/
private abbrev candidateOfRows {na nb nl nsym ncode nin nword nt ndigit outWidth : ℕ}
    {id : BorderVNP.Cube.TableEntry na nb nl nsym ncode → ℕ} {gen : Fragment IO}
    {X : UncheckedCandidate id gen nin nword nt ndigit outWidth} {report : Fin nt → ReportLayout}
    {cells : ∀ u,List (AssignedCell (report u))} (_ : X.UsesRows cells) := X

/-- Replace the parameter component after identifying the concrete arena. -/
private theorem withSourceParameters {arena : CubeArena.Layout}
    {id : BorderVNP.Cube.TableEntry arena.n arena.b arena.h arena.K arena.s → ℕ}
    {installed : SignedTaskArena.Layout} {source stored : SignedTaskArena.Parameters}
    (layout : installed=⟨arena,id,stored⟩) (parameters : source=stored) :
    installed=⟨arena,id,source⟩ := by
  cases parameters
  exact layout

local_atom "columns" => (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F
local_atom "axisCount" => BorderVNP.Cube.alphabet scales.α (l+1)

set_option cleanup.letToHave false in
private noncomputable def originalTeamsCompletions
    (values : columns) (X₀ : Type)
    (teams : X₀ → Fin (R₁+1) → PositiveTeam (cube.cubeID paid) SparseExterior.driver (l+1) w₁)
    (teamFrame : ∀ x u,((teams x u).pub 0).val=(initial₁).frame) : (statement : Prop) ×' statement :=
  let bounds := cal.frozenSpliceBounds grid
  let leaf := (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ values x₁
  let words := (geoSeed).eval x₁
  let fields := (Boundary.seedBirthPrograms S order₁ position W₁ tag₁ sites₁ edges₁ ports₁ values words).bankFields
  have cover : (CoverScale.sites (Cube D) (d₁+1):ℝ) ≤ r₁*((l+1:ℕ):ℝ)^(9/10:ℝ) := by
    rw [grid.depth_eq]
    exact cal.length.cover.2.2.2.1
  have capBound := (plan₁).frozenLeaf_bankCap tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ values x₁
  let complete := fun (capacity : ℕ) => (plan₁).substantiatedRequestWithSourceFacts (D:=D) (m:=«m») (e:=paid) (S:=S)
    (R:=R₁) (r:=r₁) («pin»:=budget₁+6) (link:=ℓ₁) (k:=l) (d:=d₁) (a:=extra₁) (s:=size₁)
    (regs:=64) (rw:=w₁) (ec:=ec₁) (width:=w₁+1)
    (copies:=copies₁) (T:=T₁) (header:=header) (order:=order₁) (digits:=w₁)
    (gen:=SparseExterior.driver) (reserve:=cap₁) (groups:=axisCount) (capacity:=capacity)
    cube φ ord chart prog₁ (geo₁).fits W₁ position sites₁ edges₁ ports₁ values words leaf.property
    seeds₁ free₁ grid.count bounds.2.1 scales.α ξ₁ bounds.1 (geo₁).literalSize bounds.2.2 number₁
    (selectedTask).cube (params₁).sourceDirectories (params₁).report.bundles (params₁).report.marked
    (Nat.clog 2 (r₁*(2*l+1)+1)) w₁ (params₁).siteWidth (params₁).bodyCap
    scales b cal.tally rfl rfl rfl rfl rfl fields cover cal.seed.choose_spec.choose_spec.2.2.2.2 capBound le_rfl
  have digitsEq : w₁=b.physical.tally (l+1) :=
    (b.sizes (Nat.succ_pos l)).2.2.1.trans (b.sizes (Nat.succ_pos l)).2.2.2.1.symm
  have layoutEq := withSourceParameters (b.frozenSignedTask_reportLayout cube l size₁ header (initial₁) (dir₁) cap₁ ceiling₁
    (located₁).outputs w₁ (located₁).directories rfl grid.depth_eq.symm rfl rfl number₁)
    (b.frozenSignedTask_sourceParameters cube l size₁ header (initial₁) (dir₁) cap₁ ceiling₁
      (located₁).outputs w₁ (located₁).directories)
  have localScale := grid.issuedReportScale (by omega)
  let originalAt := cal.frozenOriginalFactsOnTeams grid qpos position chart reader chargeFit values teams
  let result := fun prep base ownerTable issued raw h v guard =>
      let received := originalAt prep base ownerTable issued raw h v teamFrame
      let assigned := candidateOfRows received.1
      let hdr := cal.frozenOriginalHeader grid qpos position chart reader chargeFit values h v
      complete _ assigned hdr (fun _ => initial₁) arenaBase cap₁ (initial₁).frame origin₁
        digitsEq hm (stretch_one ..) (grid.block_le.trans_eq grid.link_eq) (cube.scalarDictionary_positive paid)
        (fun z => cube.scalarNumber_le_last paid (.inl z)) (cost:=1) (breadth:=breadth) (exponent:=E+2)
        (steps:=sourcePower) (by rw [one_mul]; exact localScale)
        cal.privateCell cal.sourceDigits rfl raw h ⟨v,guard⟩ received selectedTask layoutEq
  ⟨_,result⟩

/-- On each guarded source from the actual issued producer, the original
per-team rows, preservation of every protected operand, and full original
column sum all belong to the same completion of the installed candidate. -/
theorem SignedCalendarAt.frozenSubstantiatedOfTeams
    (values : columns) (X₀ : Type)
    (teams : X₀ → Fin (R₁+1) → PositiveTeam (cube.cubeID paid) SparseExterior.driver (l+1) w₁)
    (teamFrame : ∀ x u,((teams x u).pub 0).val=(initial₁).frame) :
    (originalTeamsCompletions cal grid qpos position chart reader chargeFit values X₀ teams teamFrame).1 :=
  (originalTeamsCompletions cal grid qpos position chart reader chargeFit values X₀ teams teamFrame).2

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarSubstantiatedRuns.lean
section

/-! # The original guarded completion on the selected calendar column -/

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
local_atom "copies₁" => TeamScales.width (l+1) scales.α

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)


local_atom "columns" => (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F

set_option cleanup.letToHave false in
private noncomputable def originalCalendarCompletions
    (values : columns)
    (j : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁)) : (statement : Prop) ×' statement :=
  let result := fun next =>
    cal.frozenSubstantiatedOfTeams grid qpos position chart reader chargeFit values _
      (cal.frozenPrefixTeams grid qpos position chart reader chargeFit j next)
      (cal.frozenPrefixTeams_frame grid qpos position chart reader chargeFit j next)
  ⟨_,result⟩

/-- On each guarded source from the actual issued producer, the original
per-team rows, preservation of every protected operand, and full original
column sum all belong to the same completion of the installed candidate. -/
theorem SignedCalendarAt.frozenSubstantiatedOfOriginalRuns
    (values : columns)
    (j : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁)) :
    (originalCalendarCompletions cal grid qpos position chart reader chargeFit values j).1 :=
  (originalCalendarCompletions cal grid qpos position chart reader chargeFit values j).2

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarPreparedRunAtCapacity.lean
section

/-! # The signed run request on the actual prepared calendar inverse -/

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

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)


local_atom "plan₁" => cal.seed.choose
local_atom "W₁" => cal.frozenWitness
local_atom "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local_atom "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local_atom "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local_atom "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local_atom "x₁" => fun _ : Unit => false

local_atom "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local_atom "selectedSites" => cal.frozenSites grid qpos position chart reader chargeFit

open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyCellReports CellMacro.Generator
open Shortening.PublicCapacity Diagonal.CellEntries

local_atom "scalarIDs" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local_atom "matrices" => (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F
local notation3 (prettyPrint := false) "leafAt(" vs ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ vs x₁
local notation3 (prettyPrint := false) "histAt(" vs ")" => (packHistory (leafAt(vs)) (plan₁).compiled.machine.epoch T₁).Index


local_atom "qdim" => pairedTableParameters (l+1) size₁+Fintype.card scalarIDs


local_atom "originalLayout" => cal.frozenLayout chart reader chargeFit
local_atom "originalStartup" => reader.startupArenaWith (n:=l+1) (reg:=64)
  (prog₁) (a₁) (ℓ₁) (originalLayout).header

local_atom "chosenBoot" =>
  cal.frozenSites_boots grid qpos position chart reader chargeFit (cal.frozenRouteBlock chart reader chargeFit)
local notation3 (prettyPrint := false) "sourcePin" h =>
  (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode h

set_option Elab.async false
set_option cleanup.letToHave false in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private noncomputable def atOriginalPreparedInverse
    (values : matrices)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁)) (entries : histAt(values) → ℕ)
    (valid : ∀ (i : Fin pins₁ → Bool) (hist : histAt(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool),
      cal.FrozenRouteChecks grid qpos position chart reader chargeFit values h entries i hist claim)
    (next : BootedPinStart.NativeNext (selectedTask).id ((chosenBoot).2.choose (sourcePin h))
      (selectedSites).limit.val) (capacity : ℕ) : (A : Type 1) × A :=
  let before := cal.frozenPreparationOnNativeNext grid qpos position chart reader chargeFit values h entries valid next
  let teams := cal.frozenPrefixTeams grid qpos position chart reader chargeFit h (fun z u => next z u)
  let stable := cal.frozenPrefixTeams_frame grid qpos position chart reader chargeFit h (fun z u => next z u)
  let code := cal.issuedNativeRawConstructor grid qpos position chart reader chargeFit values teams
  let facts := cal.frozenOriginalFactsOnTeams grid qpos position chart reader chargeFit values teams
  ⟨_, SeedPlan.SourceBackedRuns.atPreparation
    (SeedPlan.PhysicalRunRequest.withSourceFacts (code capacity) facts stable) before.val⟩

set_option cleanup.letToHave false in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
/-- The native report and the true admitted preparation are fixed before any
owner table, proposal or arithmetic coefficient is supplied. The header
capacity remains the actual history's input to this request. -/
noncomputable def SignedCalendarAt.frozenPreparedRunAtCapacity
    (values : matrices)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁)) (entries : histAt(values) → ℕ)
    (valid : ∀ (i : Fin pins₁ → Bool) (hist : histAt(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool),
      cal.FrozenRouteChecks grid qpos position chart reader chargeFit values h entries i hist claim)
    (next : BootedPinStart.NativeNext (selectedTask).id ((chosenBoot).2.choose (sourcePin h))
      (selectedSites).limit.val) (capacity : ℕ) :=
  (atOriginalPreparedInverse cal grid qpos position chart reader chargeFit values h entries valid next capacity).2

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalOpenedPacketBody.lean
section

/-! # The published packet body at the attained signed control cut -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM FiniteEvaluator Packing Packing.RoutingOutputs PackedHistoryCircuit

variable {w team offsets ctl live ports bundles b : ℕ} {sa : SignedTaskArena.Layout}
    (owner : Fin bundles → Fin sa.cube.cells) (headers : Fin bundles → Packing.BottomReports.BundleHeader)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {entry : Memory w}
local_atom "frame" => readings pub 0
local_atom "H" => sa.openInputs team (readings pub 0) offsets ctl live ports bundles b owner headers

/-- Every published packet word above the control table and below the
secondary cube header is unchanged at the return of the four signed
opening programs. No report or argument return is required. -/
theorem opened_body_from_publication (opened : Returns controls pub mac s entry)
    {initial written : ℕ → ℕ}
    (keep : CubeAllocation.HostRetention sa.cube frame initial written (readings entry))
    (ready : OpenSuffix.Ready H frame (readings entry) w) (place : OpenSuffix.Placement H sa.cube sa.before frame (readings entry))
    (above : frame+112 ≤ ctl) (j : ℕ) (lo : ctl+37 ≤ j) (hi : j<sa.cube.header.header) :
    readings opened.val.2.2 j=initial j := by
  have body := ((OpenSuffix.run H ready).sound opened.property).2
  exact (congrFun body j).trans ((sa.open_image_low owner headers place j (hi.trans_le sa.open_table_order.1)
    (by omega)).trans (keep.lower _ hi (by omega) (by omega)))

/-- The same control RAM also agrees with the pre-placement geometry RAM
throughout that interval. Private-slot overwrites precede the returned
region, and the compact raw directory fits below the geometry output. -/
theorem opened_body_from_geometry {origin cables cells entries rect desc gap next : ℕ}
    {geometry placed : Memory w} (rows : List Directory.Row)
    (slots : (privateLayout frame origin cables cells entries desc gap).Image (readings geometry) entries (readings placed))
    (low : frame+112 ≤ next) (space : next+7*rows.length ≤ origin)
    {written : ℕ → ℕ} (keep : CubeAllocation.HostRetention sa.cube frame
      (readings (Directory.ISA.publish placed frame next rows)) written (readings entry))
    (opened : Returns controls pub mac s entry)
    (ready : OpenSuffix.Ready H frame (readings entry) w) (place : OpenSuffix.Placement H sa.cube sa.before frame (readings entry))
    (control : ctl=controlsBase origin cables cells entries rect) (j : ℕ) (lo : ctl+37 ≤ j) (hi : j<sa.cube.header.header) :
    readings opened.val.2.2 j=readings geometry j := by
  subst ctl
  let base := controlsBase origin cables cells entries rect
  have above : origin ≤ base := by dsimp only [base,controlsBase,bases]; omega
  have after := opened_body_from_publication owner headers opened keep ready place (by omega) j lo hi
  have raw := directoryPublished_control (live:=rect) rows slots low space (j-base)
  change Directory.ISA.publish placed frame next rows (base+(j-base))=geometry (base+(j-base)) at raw
  have split : base+(j-base)=j := by change base+37 ≤ j at lo; omega
  rw [split] at raw
  exact after.trans (congrArg Fin.val raw)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end
