-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.DiagonalReferenceDeclaredGroup
import OAI.Computability.BorderVNP.DiagonalCanonicalCandidateReplay
import OAI.Computability.BorderVNP.PackedSelectedRecordRanges
import OAI.Computability.BorderVNP.PackedTerminalHistoryFields
import OAI.Computability.BorderVNP.DiagonalChargedPostProjection
import OAI.Computability.BorderVNP.PackedReportPrivateWords
import OAI.Computability.BorderVNP.PackedHistoryRoutingControls
import OAI.Computability.BorderVNP.DiagonalReturnedVisitTail
import OAI.Computability.BorderVNP.DiagonalEmittedReportFrame
import OAI.Computability.BorderVNP.DiagonalCalendarCheckedOperation
import OAI.Computability.BorderVNP.DiagonalCalendarSortedOutputWords
import OAI.Computability.BorderVNP.DiagonalCalendarTaskRoom
import OAI.Computability.BorderVNP.DiagonalCalendarNativePublicationPlacement
import OAI.Computability.BorderVNP.DiagonalCandidateReturnedScan
import OAI.Computability.BorderVNP.DiagonalRoutedSourceReports
import OAI.Computability.BorderVNP.CubeRouteCompletedPreparation
import OAI.Computability.BorderVNP.DiagonalSignedReceivedSupplyRoom
import OAI.Computability.BorderVNP.DiagonalSourcePhysicalReportCursor
import OAI.Computability.BorderVNP.DiagonalOpenedPacketBody

set_option Elab.async true

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalFrozenCandidateReportsOnReplay.lean
section

/-! # Coordinates of the selected report continuation on a replayed signed frame -/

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

open BorderVNP.Cube RoutingISA.Transmission Routing TeamContraction.JointHeader
open VPVNP.BurstRAM Packing.CellAddressCircuit GeometryFrameEncoding
open scoped BigOperators
attribute [local irreducible] Nat.clog UniversalMachine.programPrefix TeamTapeInput.digits VPVNP.BurstRAM.wordBits
set_option autoImplicit false

local notation3 (prettyPrint := false) "decl(" w ")" => Prod.mk
  (Fin.ofNat ((arena).n+1) (readCode ((arena).n+1) (w).1))
  (fun (a : Sym2 (Fin (arena).header.d)) (j : Fin ((arena).n+1)) =>
    readCode ((arena).header.cap+1) ((w).2 a j))
local_atom "reportEdgeEq" =>
  (plan.signedReportArena_cables p fit W position code sites edges ports table words good seeds free count
    pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits).symm
local_atom "hdr" => fun j : Fin (deliveries).entries =>
  W.seedUseHeader position ((bundleIdx j).2) (sourceSlot j) (boxStart j) copies
local_atom "stored" => fun j : Fin (deliveries).entries =>
  W.seedStored position code sites edges ports ch gp ((bundleIdx j).2)
local_atom "nativeFactors" => fun j : Fin (deliveries).entries =>
  W.nativeFactors position code sites edges ports ((bundleIdx j).2)

/-- The private report continuation on the selected signed public history.
Its field operands and sparse cable map both use the allocated cable rectangle.
The count is the native demand-directory length before the distinct-pair records. -/
noncomputable abbrev signedCandidateReportsOnReplay
    {mw cb lb polyWord dictionary outputs X : ℕ} {σ : Type} [Fintype σ]
    {L : WireLayout (R+1) r link} {broadcastHeader : List Bool} {pin : Fin pins → Bool}
    {pub : HeaderExterior L broadcastHeader → Fin (R+1) → Arg → Word mw}
    {mac : HeaderExterior L broadcastHeader → Fin (R+1) → TeamOpcode.Macros mw 8}
    {reg : HeaderExterior L broadcastHeader → Fin (R+1) → Bank mw}
    {mem : HeaderExterior L broadcastHeader → Fin (R+1) → Memory mw}
    {pp lp : ℕ → ℕ × ℕ} {representative : ℕ → Fin (R+1)}
    {group : Fin (arena).header.d → Fin (R+1)} {initialBase receiving : ℕ}
    {pinSites : Fin (R+1) → Pins.Layout}
    {inputFields : HeaderExterior L broadcastHeader → (u : Fin (R+1)) → Pins.ProcessorFields (pinSites u)}
    {broadcastFrame : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool}
    {I : Type*} [Fintype I] {resides : I → Fin cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    (fixed : Block (R+1)) (raw : Broadcast (arena).n (arena).header.d (arena).header.cap)
    (site : ∀ z u, CandidateSite (X:=X) arena deliveries pp lp raw representative (decl(raw)) group initialBase receiving
      (pinSites u) (inputFields z u) (broadcastFrame u) (guess u) (pub z u) (mac z u) (reg z u) (mem z u)
      resides keyID sizes net cell recv weight)
    (frame : PreparationFrame G₁ L arena (decl(raw)) broadcastHeader pin pub mac reg mem)
    (origin : Fin (R+1) → ℕ)
    (geom : Fields (B).siteRows (B).edgeRows (B).portRows cells cb lb polyWord σ)
    (input : HeaderExterior L broadcastHeader → Fin (R+1) → σ → Bool) : Prop :=
  frame.CandidateReportsOnReplay (b:=dictionary) («gap»:=parameters.privateGap) (outputs:=outputs)
    fixed task net cell recv weight raw hd site ((task).lookupFrame 0) (demandRows).length origin
    (fun v => ((B).programs v).program) (B).siteID ((B).edgeID.trans (finCongr reportEdgeEq).toEmbedding)
    (B).portID (geom.castRect rfl reportEdgeEq) input (fun j => original j)
    (fun i => live (finProdFinEquiv.symm i)) home hdr stored nativeFactors (B).slot

set_option maxHeartbeats 3600000 in
/-- On the selected directory the checked report replay supplies precisely
the continuation after ownership. The scanner population contains the native
demands, and the frozen original bundles are read at the common public frame. -/
theorem signedCandidateReports_afterOwned
    {mw cb lb polyWord dictionary outputs X : ℕ} {σ : Type} [Fintype σ]
    {L : WireLayout (R+1) r link} {broadcastHeader : List Bool} {pin : Fin pins → Bool}
    {pub : HeaderExterior L broadcastHeader → Fin (R+1) → Arg → Word mw}
    {mac : HeaderExterior L broadcastHeader → Fin (R+1) → TeamOpcode.Macros mw 8}
    {reg : HeaderExterior L broadcastHeader → Fin (R+1) → Bank mw}
    {mem : HeaderExterior L broadcastHeader → Fin (R+1) → Memory mw}
    {pp lp : ℕ → ℕ × ℕ} {representative : ℕ → Fin (R+1)}
    {group : Fin (arena).header.d → Fin (R+1)} {initialBase receiving : ℕ}
    {pinSites : Fin (R+1) → Pins.Layout}
    {inputFields : HeaderExterior L broadcastHeader → (u : Fin (R+1)) → Pins.ProcessorFields (pinSites u)}
    {broadcastFrame : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool}
    {I : Type*} [Fintype I] {resides : I → Fin cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    (fixed : Block (R+1)) (raw : Broadcast (arena).n (arena).header.d (arena).header.cap)
    (site : ∀ z u, CandidateSite (X:=X) arena deliveries pp lp raw representative (decl(raw)) group initialBase receiving
      (pinSites u) (inputFields z u) (broadcastFrame u) (guess u) (pub z u) (mac z u) (reg z u) (mem z u)
      resides keyID sizes net cell recv weight)
    (frame : PreparationFrame G₁ L arena (decl(raw)) broadcastHeader pin pub mac reg mem)
    (origin : Fin (R+1) → ℕ)
    (geom : Fields (B).siteRows (B).edgeRows (B).portRows cells cb lb polyWord σ)
    (input : HeaderExterior L broadcastHeader → Fin (R+1) → σ → Bool)
    (reached : plan.signedCandidateReportsOnReplay (dictionary:=dictionary) (outputs:=outputs)
      p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ calibrated
      lit hd number parameters arenaBase profileBits fixed raw site frame origin geom input) :
    frame.AfterOwned task fixed (packed).label recv weight ((task).lookupFrame 0) (demandRows).length
      (plan.signedReportSources p fit W position code sites edges ports table words good seeds free count pos num hp
        q cube α ξ calibrated lit hd number parameters arenaBase profileBits (fun _ => initialBase) origin) := by
  exact frame.afterOwnedFromSites (b:=dictionary) («gap»:=parameters.privateGap) (outputs:=outputs)
    fixed task net cell recv weight raw hd site ((task).lookupFrame 0) (demandRows).length origin
    (fun v => ((B).programs v).program) (B).siteID ((B).edgeID.trans (finCongr reportEdgeEq).toEmbedding)
    (B).portID (geom.castRect rfl reportEdgeEq) input (fun j => original j)
    (fun i => live (finProdFinEquiv.symm i)) home hdr stored nativeFactors (B).slot reached

/-- A single independent report observation at the selected source numbering. -/
noncomputable abbrev signedCandidateReportTest
    {mw cb lb polyWord dictionary outputs X : ℕ} {σ : Type} [Fintype σ]
    {L : WireLayout (R+1) r link} {broadcastHeader : List Bool} {pin : Fin pins → Bool}
    {pub : HeaderExterior L broadcastHeader → Fin (R+1) → Arg → Word mw}
    {mac : HeaderExterior L broadcastHeader → Fin (R+1) → TeamOpcode.Macros mw 8}
    {reg : HeaderExterior L broadcastHeader → Fin (R+1) → Bank mw}
    {mem : HeaderExterior L broadcastHeader → Fin (R+1) → Memory mw}
    {pp lp : ℕ → ℕ × ℕ} {representative : ℕ → Fin (R+1)}
    {group : Fin (arena).header.d → Fin (R+1)} {initialBase receiving : ℕ}
    {pinSites : Fin (R+1) → Pins.Layout}
    {inputFields : HeaderExterior L broadcastHeader → (u : Fin (R+1)) → Pins.ProcessorFields (pinSites u)}
    {broadcastFrame : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool}
    {I : Type*} [Fintype I] {resides : I → Fin cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    (fixed : Block (R+1)) (raw : Broadcast (arena).n (arena).header.d (arena).header.cap)
    (site : ∀ z u, CandidateSite (X:=X) arena deliveries pp lp raw representative (decl(raw)) group initialBase receiving
      (pinSites u) (inputFields z u) (broadcastFrame u) (guess u) (pub z u) (mac z u) (reg z u) (mem z u)
      resides keyID sizes net cell recv weight)
    (frame : PreparationFrame G₁ L arena (decl(raw)) broadcastHeader pin pub mac reg mem)
    (origin : Fin (R+1) → ℕ)
    (geom : Fields (B).siteRows (B).edgeRows (B).portRows cells cb lb polyWord σ)
    (input : HeaderExterior L broadcastHeader → Fin (R+1) → σ → Bool) (stage : TeamContraction.CandidateReportStage) : Prop :=
  frame.ReportTest (b:=dictionary) («gap»:=parameters.privateGap) (outputs:=outputs)
    fixed task net cell recv weight raw hd site ((task).lookupFrame 0) (demandRows).length origin
    (fun v => ((B).programs v).program) (B).siteID ((B).edgeID.trans (finCongr reportEdgeEq).toEmbedding)
    (B).portID (geom.castRect rfl reportEdgeEq) input (fun j => original j)
    (fun i => live (finProdFinEquiv.symm i)) home hdr stored nativeFactors (B).slot stage

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalIssuedCandidateReportsOnReplay.lean
section

/-! # The selected source report predicate on its native field and input -/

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

variable {SeedInput : Type} [Fintype SeedInput] (x : SeedInput → Bool)
local_atom "words" => ((plan.execute G₀ order position SeedInput).choose).eval x
local_atom "good" => (plan.frozenLeaf G₀ order position W code sites edges ports table x).property
variable (seeds : ∀ h, ∀ i : Fin S.rounds,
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
    (q : (packHistory (plan.frozenLeaf (tapeTemplate p fit pins) order position W code sites edges ports table x)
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

open BorderVNP.Cube RoutingISA.Transmission Routing TeamContraction.JointHeader
open VPVNP.BurstRAM Packing.CellAddressCircuit GeometryFrameEncoding
open scoped BigOperators
attribute [local irreducible] Nat.clog UniversalMachine.programPrefix TeamTapeInput.digits VPVNP.BurstRAM.wordBits
set_option autoImplicit false

local notation3 (prettyPrint := false) "decl(" w ")" => Prod.mk
  (Fin.ofNat ((arena).n+1) (readCode ((arena).n+1) (w).1))
  (fun (a : Sym2 (Fin (arena).header.d)) (j : Fin ((arena).n+1)) =>
    readCode ((arena).header.cap+1) ((w).2 a j))
/-- The retained report predicate at this actual issued history, including its
selected physical geometry input and the true report-writer family. -/
noncomputable abbrev frozenCandidateReportsOnReplay
    {mw : ℕ}
    (origin : Fin (R+1) → ℕ)
    (wr : WidthRanges S (d+1) T (60*logWidth r (k+1))) (hm : 0 < «m»)
    {reserve : ℕ} (widths : ℕ → ℕ)
    (ord : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r (k+1)) j ≃ Fin (widths j))
    (bf : broadcastWidth (fan S) widths T ≤ reserve)
    (vf : (boundaryShape S (d+1) T).sites ≤ 2^(60*logWidth r (k+1)))
    {cellBits : ℕ} (cf : cells ≤ 2^cellBits) (extend : 60*logWidth r (k+1) ≤ «mw»)
    {X : ℕ}
    {L : WireLayout (R+1) r link} {broadcastHeader : List Bool} {pin : Fin pins → Bool}
    {pub : HeaderExterior L broadcastHeader → Fin (R+1) → Arg → Word mw}
    {mac : HeaderExterior L broadcastHeader → Fin (R+1) → TeamOpcode.Macros mw 8}
    {reg : HeaderExterior L broadcastHeader → Fin (R+1) → Bank mw}
    {mem : HeaderExterior L broadcastHeader → Fin (R+1) → Memory mw}
    {pp lp : ℕ → ℕ × ℕ} {representative : ℕ → Fin (R+1)}
    {group : Fin (arena).header.d → Fin (R+1)} {initialBase receiving : ℕ}
    {pinSites : Fin (R+1) → Pins.Layout}
    {inputFields : HeaderExterior L broadcastHeader → (u : Fin (R+1)) → Pins.ProcessorFields (pinSites u)}
    {broadcastFrame : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool}
    {I : Type*} [Fintype I] {resides : I → Fin cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    (fixed : Block (R+1)) (raw : Broadcast (arena).n (arena).header.d (arena).header.cap)
    (site : ∀ z u, CandidateSite (X:=X) arena deliveries pp lp raw representative (decl(raw)) group initialBase receiving
      (pinSites u) (inputFields z u) (broadcastFrame u) (guess u) (pub z u) (mac z u) (reg z u) (mem z u)
      resides keyID sizes net cell recv weight)
    (frame : PreparationFrame G₁ L arena (decl(raw)) broadcastHeader pin pub mac reg mem) : Prop :=
  let data := plan.frozenIssuedReportGeometry G₀ order position W code sites edges ports table x wr hm
    widths ord bf G₁ number vf cf extend q
  plan.signedCandidateReportsOnReplay (dictionary:=Packing.BottomReports.BundleSort.markedDepth cells (deliveries).entries) (outputs:=0) p fit W position code sites edges
    ports table words good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase
    profileBits fixed raw site frame origin data.1 (fun _ _ => data.2)

/-- The certificate retained on this frame supplies the report continuation
on the same original source. -/
noncomputable abbrev frozenCandidateReportsAfterOwned
    {mw : ℕ}
    (origin : Fin (R+1) → ℕ)
    (wr : WidthRanges S (d+1) T (60*logWidth r (k+1))) (hm : 0 < «m»)
    {reserve : ℕ} (widths : ℕ → ℕ)
    (ord : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r (k+1)) j ≃ Fin (widths j))
    (bf : broadcastWidth (fan S) widths T ≤ reserve)
    (vf : (boundaryShape S (d+1) T).sites ≤ 2^(60*logWidth r (k+1)))
    {cellBits : ℕ} (cf : cells ≤ 2^cellBits) (extend : 60*logWidth r (k+1) ≤ «mw»)
    {X : ℕ}
    {L : WireLayout (R+1) r link} {broadcastHeader : List Bool} {pin : Fin pins → Bool}
    {pub : HeaderExterior L broadcastHeader → Fin (R+1) → Arg → Word mw}
    {mac : HeaderExterior L broadcastHeader → Fin (R+1) → TeamOpcode.Macros mw 8}
    {reg : HeaderExterior L broadcastHeader → Fin (R+1) → Bank mw}
    {mem : HeaderExterior L broadcastHeader → Fin (R+1) → Memory mw}
    {pp lp : ℕ → ℕ × ℕ} {representative : ℕ → Fin (R+1)}
    {group : Fin (arena).header.d → Fin (R+1)} {initialBase receiving : ℕ}
    {pinSites : Fin (R+1) → Pins.Layout}
    {inputFields : HeaderExterior L broadcastHeader → (u : Fin (R+1)) → Pins.ProcessorFields (pinSites u)}
    {broadcastFrame : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool}
    {I : Type*} [Fintype I] {resides : I → Fin cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    (fixed : Block (R+1)) (raw : Broadcast (arena).n (arena).header.d (arena).header.cap)
    (site : ∀ z u, CandidateSite (X:=X) arena deliveries pp lp raw representative (decl(raw)) group initialBase receiving
      (pinSites u) (inputFields z u) (broadcastFrame u) (guess u) (pub z u) (mac z u) (reg z u) (mem z u)
      resides keyID sizes net cell recv weight)
    (frame : PreparationFrame G₁ L arena (decl(raw)) broadcastHeader pin pub mac reg mem) :=
  let data := plan.frozenIssuedReportGeometry G₀ order position W code sites edges ports table x wr hm
    widths ord bf G₁ number vf cf extend q
  plan.signedCandidateReports_afterOwned (dictionary:=Packing.BottomReports.BundleSort.markedDepth cells (deliveries).entries)
    (outputs:=0) p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits fixed raw site frame origin data.1 (fun _ _ => data.2)

/-- The indicated constituent of the issued report continuation on the original history. -/
noncomputable abbrev frozenCandidateReportTest
    {mw : ℕ}
    (origin : Fin (R+1) → ℕ)
    (wr : WidthRanges S (d+1) T (60*logWidth r (k+1))) (hm : 0 < «m»)
    {reserve : ℕ} (widths : ℕ → ℕ)
    (ord : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r (k+1)) j ≃ Fin (widths j))
    (bf : broadcastWidth (fan S) widths T ≤ reserve)
    (vf : (boundaryShape S (d+1) T).sites ≤ 2^(60*logWidth r (k+1)))
    {cellBits : ℕ} (cf : cells ≤ 2^cellBits) (extend : 60*logWidth r (k+1) ≤ «mw»)
    {X : ℕ}
    {L : WireLayout (R+1) r link} {broadcastHeader : List Bool} {pin : Fin pins → Bool}
    {pub : HeaderExterior L broadcastHeader → Fin (R+1) → Arg → Word mw}
    {mac : HeaderExterior L broadcastHeader → Fin (R+1) → TeamOpcode.Macros mw 8}
    {reg : HeaderExterior L broadcastHeader → Fin (R+1) → Bank mw}
    {mem : HeaderExterior L broadcastHeader → Fin (R+1) → Memory mw}
    {pp lp : ℕ → ℕ × ℕ} {representative : ℕ → Fin (R+1)}
    {group : Fin (arena).header.d → Fin (R+1)} {initialBase receiving : ℕ}
    {pinSites : Fin (R+1) → Pins.Layout}
    {inputFields : HeaderExterior L broadcastHeader → (u : Fin (R+1)) → Pins.ProcessorFields (pinSites u)}
    {broadcastFrame : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool}
    {I : Type*} [Fintype I] {resides : I → Fin cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    (fixed : Block (R+1)) (raw : Broadcast (arena).n (arena).header.d (arena).header.cap)
    (site : ∀ z u, CandidateSite (X:=X) arena deliveries pp lp raw representative (decl(raw)) group initialBase receiving
      (pinSites u) (inputFields z u) (broadcastFrame u) (guess u) (pub z u) (mac z u) (reg z u) (mem z u)
      resides keyID sizes net cell recv weight)
    (frame : PreparationFrame G₁ L arena (decl(raw)) broadcastHeader pin pub mac reg mem) (stage : TeamContraction.CandidateReportStage) : Prop :=
  let data := plan.frozenIssuedReportGeometry G₀ order position W code sites edges ports table x wr hm
    widths ord bf G₁ number vf cf extend q
  plan.signedCandidateReportTest (dictionary:=Packing.BottomReports.BundleSort.markedDepth cells (deliveries).entries) (outputs:=0) p fit W position code sites edges
    ports table words good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase
    profileBits fixed raw site frame origin data.1 (fun _ _ => data.2) stage

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalIssuedPrivateWordReadback.lean
section

/-! # The geometry and private words read from the original frozen packet -/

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
local_atom "C" => plan.compiled
local_atom "mass" => initialMass (D:=D) (k+1) r d copies header
local_atom "budget" => boundaryBudget S mass
local_atom "word₀" => 60*logWidth r (k+1)
local_atom "seedBlock" => GridHosts.inputBlockWidth r (k+1) axes d
local_atom "seedCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local_atom "desc" => seedDescriptionWidth (k+1) r axes d (header*logWidth r (k+1)) (BottomGridBank.bodyBudget seedCap)

variable {SeedInput : Type} [Fintype SeedInput] (x : SeedInput → Bool)
local_atom "words" => ((plan.execute G₀ order position SeedInput).choose).eval x
local_atom "good" => (plan.frozenLeaf G₀ order position W code sites edges ports table x).property
variable (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local_atom "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local_atom "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local_atom "M" => (C).machine
local_atom "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (plan.frozenLeaf (tapeTemplate p fit pins) order position W code sites edges ports table x)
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
local_atom "gap" => parameters.privateGap
local_atom "deliveries" => freeDirectory R r ((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))
  link tiles seedBlock ((fan S)^T*tiles) desc
local_atom "original" => originalDescriptionRows M leaf q deliveries rfl order
local_atom "live" => (Equiv.refl (FreeBlock R tiles)).toEmbedding
local_atom "B" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap

variable (arenaBase profileBits : ℕ)
local_atom "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
open BorderVNP.Cube VPVNP.BurstRAM VPVNP.VerifierNetwork
open Packing.RoutingOutputs Packing.CellAddressCircuit GeometryFrameEncoding DiagonalResidueRAM

variable {mw reserve cellBits : ℕ}
    (wr : WidthRanges S (d+1) T (60*logWidth r (k+1))) (hm : 0 < «m»)
    (widths : ℕ → ℕ)
    (ord : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r (k+1)) j ≃ Fin (widths j))
    (bf : broadcastWidth (fan S) widths T ≤ reserve)
    (vf : (boundaryShape S (d+1) T).sites ≤ 2^(60*logWidth r (k+1)))
    (cf : cells ≤ 2^cellBits) (extend : 60*logWidth r (k+1) ≤ «mw»)
    (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (origin : ℕ) (mem : Memory mw)

local_atom "data" => plan.frozenIssuedReportGeometry G₀ order position W code sites edges ports table x
  wr hm widths ord bf G₁ number vf cf extend q
local_atom "rawPins" => @TerminalCells.originalPins ((fan S)^T) tiles _ sitePos
  (RowTrace.flatOffset (RowTrace.compiledOffset S (d+1)) T)
local_atom "reportEdgeEq" =>
  (plan.signedReportArena_cables p fit W position code sites edges ports table words good seeds free count
    pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits).symm
local_atom "rest" => Frame.initial (fun _ : Outputs 0 mw => Sum.inr false)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 4000000 in
/-- The geometry image and private words of the attained terminal packet are precisely
those of the numbered sites, ports and cable rectangle read by the report program.
Its empty output tail contributes no extra words. -/
theorem frozenCandidateReportFieldWords
    (issued : Image (data).1 rawPins (id : Fin ((R+1)*tiles) → Fin ((R+1)*tiles)) (data).2 origin (readings mem) ∧
      ∀ i : Fin (cells+((deliveries).entries+cells)),
        readings mem (origin+(B).edgeRows*3+RoutingOutputs.count (B).edgeRows cells (deliveries).entries ((deliveries).teams*(deliveries).sites)+i.val) =
          ParseBatchSort.value (fun j => (privateViews (data).1 rawPins).eval (data).2 (i,j))) :
    Image ((data).1.castRect rfl reportEdgeEq) ((B).siteID ∘ original) ((B).portID ∘ live ∘ finProdFinEquiv.symm)
        (data).2 origin (readings mem) ∧
      ∀ i : Fin (((arena).cells+((deliveries).entries+(arena).cells))+0),
        mem (origin+(arena).cables*3+RoutingOutputs.count (arena).cables (arena).cells (deliveries).entries ((deliveries).teams*(deliveries).sites)+i.val) =
          word mw (ParseBatchSort.value fun j => (withPrivateViews ((data).1.castRect rfl reportEdgeEq)
            ((B).siteID ∘ original) rest).eval (data).2 (.inl (i,j))) := by
  have named : rawPins=(B).siteID ∘ original :=
    plan.frozen_original_pins G₀ order position W code sites edges ports table x q deliveries sitePos
  constructor
  · apply Image.castCables
    exact plan.frozen_routing_image G₀ order position W code sites edges ports table x q deliveries sitePos
      (data).1 (data).2 origin (readings mem) issued.1
  · apply castCables_privateWords reportEdgeEq
    apply privateWords_without_tail
    intro i
    exact (issued.2 i).trans (congrArg
      (fun pins => ParseBatchSort.value (fun j => (privateViews (data).1 pins).eval (data).2 (i,j))) named)

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarFrozenReportK.lean
section

/-! # The actual report-writer predicate retained by the admitted calendar frame -/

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
local_atom "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local_atom "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local_atom "fresh₁" => (initial₁).next+7*(directory₁).candidates
local_atom "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local_atom "P₁" => (signedProgram (cube.cubeID paid)).program
local_atom "free₁" => (selectedSites).enrichedFree prog₁ P₁ (l+1) ec₁ ℓ₁
local_atom "geoSeed" => ((plan₁).execute tape₁ order₁ position Unit).choose
local_atom "widths₁" => fun i =>
  Fintype.card (Machine.Guess S (d₁+1) (fun _ _ => 60*logWidth r₁ (l+1)) i)
local_atom "slots₁" => fun i =>
  Fintype.equivFin (Machine.Guess S (d₁+1) (fun _ _ => 60*logWidth r₁ (l+1)) i)
local_atom "fit₁" => (plan₁).profile_order_fits widths₁ slots₁
local_atom "arenaBase" =>
  Allocation.stop ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁ w₁
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit

local_atom "addresses" => reader.deployedReferenceAddresses initial₁ selectedTask directory₁
  (adviceOffsetWith prog₁ r₁ 32 64 w₁ (l+1)) outside₁ fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local_atom "hold₁" => cal.frozenRouteBlock chart reader chargeFit
local_atom "boots₁" => cal.frozenSites_boots grid qpos position chart reader chargeFit hold₁
local_atom "bounds₁" => cal.frozenSpliceBounds grid
local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local notation3 (prettyPrint := false) "codec(" v ")" => ((plan₁).compiled.machine.nativeCode (leaf(v))
   geoSeed x₁ rfl widths₁ slots₁ fit₁).toEmbedding.trans (Function.Embedding.subtype _)
local_atom "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local_atom "numberIDs" => (Fintype.equivFin identifiers).toEmbedding.trans Fin.valEmbedding
local_atom "qdim" => pairedTableParameters (l+1) size₁+Fintype.card identifiers
local notation3 (prettyPrint := false) "fullPin" h => (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode h

/-- Retain the physical report writer on precisely this calendar history. The
remaining arguments are the chosen block, broadcast, original candidate sites,
and their common preparation frame on the recovered wire layout. -/
noncomputable abbrev SignedCalendarAt.frozenReportK
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F) (hist : history(values)) :=
  let fields := (cal.frozenPacketInputs grid position) grid.sites_pos
  let small := fields.2.1
  @SeedPlan.frozenCandidateReportsOnReplay D «m» _ F identifiers _ paid S R₁ r₁ pins₁ ℓ₁ l d₁ extra₁ 64 w₁ ec₁
    (w₁+1) size₁ copies₁ T₁ header Q plan₁ prog₁ (geo₁).fits order₁ W₁ position tag₁ _ _ _ sites₁ edges₁
    ports₁ values Unit _ x₁ (fun t i z => ((ExternalSew.RowTrace.seedNumber S (d₁+1) t i) z).val) free₁ grid.count
    (Sum.inl : paid.Entry → identifiers) numberIDs (bounds₁).2.1 hist K _ cube scales.α ξ₁ (bounds₁).1
    (geo₁).literalSize (bounds₁).2.2 _ number₁ (selectedTask).p arenaBase cap₁ w₁ (fun _ => origin₁)
    cal.seed.choose_spec.choose hm _ widths₁ slots₁ fit₁ small.2.2.2.2.2 _
    (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self _) small.2.2.2.2.1)) small.2.2.2.1

/-- Use the retained candidate certificate to run the calibrated frame's report-path builder. -/
noncomputable abbrev SignedCalendarAt.frozenReportKAfterOwned
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F) (hist : history(values)) :=
  let fields := (cal.frozenPacketInputs grid position) grid.sites_pos
  let small := fields.2.1
  @SeedPlan.frozenCandidateReportsAfterOwned D «m» _ F identifiers _ paid S R₁ r₁ pins₁ ℓ₁ l d₁ extra₁ 64 w₁ ec₁
    (w₁+1) size₁ copies₁ T₁ header Q plan₁ prog₁ (geo₁).fits order₁ W₁ position tag₁ _ _ _ sites₁ edges₁
    ports₁ values Unit _ x₁ (fun t i z => ((ExternalSew.RowTrace.seedNumber S (d₁+1) t i) z).val) free₁ grid.count
    (Sum.inl : paid.Entry → identifiers) numberIDs (bounds₁).2.1 hist K _ cube scales.α ξ₁ (bounds₁).1
    (geo₁).literalSize (bounds₁).2.2 _ number₁ (selectedTask).p arenaBase cap₁ w₁ (fun _ => origin₁)
    cal.seed.choose_spec.choose hm _ widths₁ slots₁ fit₁ small.2.2.2.2.2 _
    (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self _) small.2.2.2.2.1)) small.2.2.2.1

/-- One observation on the report continuation at the chosen words and port numbering. -/
noncomputable abbrev SignedCalendarAt.frozenReportTest
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F) (hist : history(values)) :=
  let fields := (cal.frozenPacketInputs grid position) grid.sites_pos
  let small := fields.2.1
  @SeedPlan.frozenCandidateReportTest D «m» _ F identifiers _ paid S R₁ r₁ pins₁ ℓ₁ l d₁ extra₁ 64 w₁ ec₁
    (w₁+1) size₁ copies₁ T₁ header Q plan₁ prog₁ (geo₁).fits order₁ W₁ position tag₁ _ _ _ sites₁ edges₁
    ports₁ values Unit _ x₁ (fun t i z => ((ExternalSew.RowTrace.seedNumber S (d₁+1) t i) z).val) free₁ grid.count
    (Sum.inl : paid.Entry → identifiers) numberIDs (bounds₁).2.1 hist K _ cube scales.α ξ₁ (bounds₁).1
    (geo₁).literalSize (bounds₁).2.2 _ number₁ (selectedTask).p arenaBase cap₁ w₁ (fun _ => origin₁)
    cal.seed.choose_spec.choose hm _ widths₁ slots₁ fit₁ small.2.2.2.2.2 _
    (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self _) small.2.2.2.2.1)) small.2.2.2.1

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarNumberedPrivateFields.lean
section

/-! # The calendar geometry's private fields at their numbered report addresses -/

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
local_atom "widths₁" => fun i =>
  Fintype.card (Machine.Guess S (d₁+1) (fun _ _ => 60*logWidth r₁ (l+1)) i)
local_atom "slots₁" => fun i =>
  Fintype.equivFin (Machine.Guess S (d₁+1) (fun _ _ => 60*logWidth r₁ (l+1)) i)
local_atom "fit₁" => (plan₁).profile_order_fits widths₁ slots₁
local_atom "arenaBase" =>
  Allocation.stop ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁ w₁
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit

local_atom "addresses" => reader.deployedReferenceAddresses initial₁ selectedTask directory₁
  (adviceOffsetWith prog₁ r₁ 32 64 w₁ (l+1)) outside₁ fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local_atom "bounds₁" => cal.frozenSpliceBounds grid
local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local_atom "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local_atom "numberIDs" => (Fintype.equivFin identifiers).toEmbedding.trans Fin.valEmbedding

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- The actual issued natural-valued geometry and private fields yield every
native word of the selected report at the physical origin of its reader. -/
noncomputable def SignedCalendarAt.numberedPrivateFieldReadback
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F) (hist : history(values))
    (mem : Memory w₁) (issued : cal.IssuedPrivateFields grid qpos position chart reader chargeFit values hist (readings mem)) :=
  let rawOrigin := Allocation.dest ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁
  have baseEq : rawOrigin=origin₁ := by
    rw [(cal.frozenSourceRoom grid qpos position chart reader chargeFit).1,(located₁).reserved_size]
  let sizes := (cal.frozenPacketInputs grid position grid.sites_pos).2.1
  PLift.up (
    (plan₁).frozenCandidateReportFieldWords (D:=D) (m:=«m») (e:=paid) (S:=S) (R:=R₁) (r:=r₁) (pins:=pins₁)
      (link:=ℓ₁) (k:=l) (d:=d₁) (a:=extra₁) (regs:=64) (rw:=w₁) (ec:=ec₁) (width:=w₁+1)
      (s:=size₁) (copies:=copies₁) (T:=T₁) (header:=header) (work:=Q)
      prog₁ (geo₁).fits W₁ position tag₁ sites₁ edges₁ ports₁ values x₁
      (fun t i z => ((ExternalSew.RowTrace.seedNumber S (d₁+1) t i) z).val) free₁ grid.count
      (Sum.inl : paid.Entry → identifiers) numberIDs (bounds₁).2.1 hist cube scales.α ξ₁ (bounds₁).1
      (geo₁).literalSize (bounds₁).2.2 number₁ (selectedTask).p arenaBase cap₁
      cal.seed.choose_spec.choose hm widths₁ slots₁ fit₁ sizes.2.2.2.2.2
      (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self _) sizes.2.2.2.2.1)) sizes.2.2.2.1
      grid.sites_pos origin₁ mem (by
        rw [←baseEq]
        exact issued))

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarSiteReportPublication.lean
section

/-! # The selected frame's report publication from its attained geometry and placement -/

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
local_atom "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local_atom "x₁" => fun _ : Unit => false

local_atom "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local_atom "table₁" => (located₁).raw.reserve ceiling₁
local_atom "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local_atom "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local_atom "fresh₁" => (initial₁).next+7*(directory₁).candidates
local_atom "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit

local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index

open JointHeader Routing RoutingISA.Evaluator.SignedPrep Packing.RoutingOutputs VPVNP.VerifierNetwork
local_atom "planner₁" => cal.frozenPlannerTask grid qpos position chart reader chargeFit
local_atom "geometry₁" => (selectedTask).withNetwork
  (Fintype.card (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1)))
  ((boundaryShape S (d₁+1) T₁).edges+4*(R₁+1)*tiles)
local_atom "nativePin" => SignedTaskArena.rawAddress initial₁ (geometry₁).cube.header.profile
  (geometry₁).cube.n (geometry₁).cube.header.d (geometry₁).cube.header.cap
local_atom "tabs" => bases origin₁ (planner₁).cube.cables (planner₁).cube.cells (dir₁).entries
local_atom "controlsAt" => controlsBase origin₁ (planner₁).cube.cables (planner₁).cube.cells
  (dir₁).entries ((dir₁).teams*(dir₁).sites)
local_atom "rankDepth" => BottomReports.BundleSort.markedDepth (planner₁).cube.cells (dir₁).entries

/-- Publication on every admissible typed site and preparation frame of the
frozen calendar, using its physical placements and terminal geometry. -/
noncomputable def SignedCalendarAt.SiteReportPublicationAt.{u} : Prop :=
  ∀
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F) (hist : history(values))
    {X : ℕ} {wire : WireLayout (R₁+1) r₁ ℓ₁} {broadcastHeader : List Bool} {pin : Fin pins₁ → Bool}
    {pub : HeaderExterior wire broadcastHeader → Fin (R₁+1) → Arg → Word w₁}
    {mac : HeaderExterior wire broadcastHeader → Fin (R₁+1) → TeamOpcode.Macros w₁ 8}
    {reg : HeaderExterior wire broadcastHeader → Fin (R₁+1) → Bank w₁}
    {mem : HeaderExterior wire broadcastHeader → Fin (R₁+1) → Memory w₁}
    {pp lp : ℕ → ℕ × ℕ} {representative : ℕ → Fin (R₁+1)}
    {group : Fin (planner₁).cube.header.d → Fin (R₁+1)} {initialBase receiving : ℕ}
    {pinSites : Fin (R₁+1) → Pins.Layout}
    {inputFields : HeaderExterior wire broadcastHeader → (u : Fin (R₁+1)) → Pins.ProcessorFields (pinSites u)}
    {broadcastFrame : Fin (R₁+1) → BroadcastFrame} {guess : Fin (R₁+1) → ℕ → Bool}
    {I : Type u} [Fintype I] {resides : I → Fin (planner₁).cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    (fixed : Block (R₁+1)) (raw : CheckedBroadcast (planner₁).cube) (site : _) (frame : _),
    let target := cal.frozenReportTest grid qpos position chart reader chargeFit values hist
      (X:=X) (L:=wire) (broadcastHeader:=broadcastHeader) (pin:=pin) (pub:=pub) (mac:=mac)
      (reg:=reg) (mem:=mem) (pp:=pp) (lp:=lp) (representative:=representative) (group:=group)
      (initialBase:=initialBase) (receiving:=receiving) (pinSites:=pinSites) (inputFields:=inputFields)
      (broadcastFrame:=broadcastFrame) (guess:=guess) (I:=I) (resides:=resides) (keyID:=keyID) (sizes:=sizes)
      fixed raw.val site frame .publication
    (∀ z u, let s := site z u
      let base := (pub z u 0).val
      s.old=routingExtension ((planner₁).extension nativePin (broadcastFrame u).team w₁ (signedBudgetWords w₁ outside₁))
        dir₁ origin₁ (planner₁).cube.cables (planner₁).cube.cells ∧
      s.control=controlsAt ∧ (planner₁).OpenRoom base (tabs).ends controlsAt (tabs).livePairs
        ((dir₁).teams*(dir₁).sites) (dir₁).entries (2^rankDepth) w₁ ∧
      (privateLayout base origin₁ (planner₁).cube.cables (planner₁).cube.cells (dir₁).entries (dir₁).description
        (selectedTask).p.privateGap).Image (readings s.geometry) (dir₁).entries (readings s.middle) ∧
      base+112≤receiving ∧ receiving+7*(dir₁).candidates≤origin₁) →
    (∀ z u, cal.IssuedPrivateFields grid qpos position chart reader chargeFit values hist (readings (site z u).geometry)) →
    target

set_option maxRecDepth 15000 in
set_option maxHeartbeats 500000 in
/-- The emitted private words and the acquired site placements give the
complete original report publication on every selected processor. -/
theorem SignedCalendarAt.frozenSiteReportPublication.{u} :
    SignedCalendarAt.SiteReportPublicationAt.{u} cal grid qpos position chart reader chargeFit := by
  intro values hist X wire broadcastHeader pin pub mac reg mem pp lp representative group
    initialBase receiving pinSites inputFields broadcastFrame guess I instI resides keyID sizes fixed raw site frame
    target placed read
  refine fun z => ?_
  have words (u : Fin (R₁+1)) := (cal.numberedPrivateFieldReadback grid qpos position chart reader chargeFit
    values hist (site z u).geometry (read z u)).down
  exact ⟨{ old := fun _ => signedBudgetWords w₁ outside₁
           pin := nativePin
           subtotal := w₁
           literal := fun u => (placed z u).1
           address := fun u => (placed z u).2.1
           space := fun u => (placed z u).2.2.1
           image := fun u => (words u).1
           place := fun u => (placed z u).2.2.2.1
           low := fun u => (placed z u).2.2.2.2.1
           reserve := fun u => (placed z u).2.2.2.2.2
           rest := fun _ => Frame.initial (fun _ => Sum.inr false)
           words := fun u => (words u).2 }⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCandidateReturnedRouteOwner.lean
section

/-! # The native owner read by one returning candidate on its matching route -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally TeamContraction JointHeader
open PackedHistoryCircuit Packing Packing.Directory LocalRow Transmission Crossing Scatter.Assignment

variable {w R budget : ℕ} (task : SignedTaskArena.Layout) {D : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    (raw : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
local_atom "decl" => Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) raw.1))
  (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (raw.2 p j))
variable {frame receiving : ℕ} {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {mem : Memory w}
    {I : Type*} [Fintype I] {host : I → Fin task.cube.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {dim : ℕ} {P : Type*} {bits : P → ℕ} {N : Network dim P bits} {cell : N.Site → Fin task.cube.cells}
    {A : Type*} [Fintype A] (recv : A → Fin task.cube.cells) (amount : A → ℕ)
    (label : Fin task.cube.cells → Label (task.cube.n+1) task.cube.header.d)
local_atom "group" => fun j : Fin task.cube.header.d =>
  TeamNative.owner R (declarationWeight task.cube.header.blocks task.cube.b task.cube.K task.cube.h decl label recv amount) j.val
local_atom "representative" => fun c : ℕ =>
  if hc : c<task.cube.cells then group (label ⟨c,hc⟩ (decl).1) else 0
local_atom "owners" =>
  greedyOwner (blocks:=task.cube.header.blocks) (K:=task.cube.K) (h:=task.cube.h) R task.cube.b task.cube.s label recv amount

local_atom "siteType" => CandidateSite (R:=R) (X:=budget) task.cube D pp lp raw
  representative decl group frame receiving pins fields f guess pub mac reg mem host key sizes N cell recv amount
local notation3 (prettyPrint := false) "prior(" localSite ")" => readings (localSite).published.val.2.2
local notation3 (prettyPrint := false) "entry(" localSite ")" => readings (localSite).receipt.history.dataInput
local notation3 (prettyPrint := false) "input(" localSite ")" => powerHeaderImage task.cube f.dst (readings (localSite).receipt.labeling.val.2.2)

/-- The returned native schedule stores the receiver determined by the actual
advertised declaration. A matching route gives that same greedy receiver on
every original cell, including one with an empty local report bank. -/
theorem CandidateSite.returned_route_owners (site : siteType) (q : NativeAssignments.Routed (b:=task.cube.b) (s:=task.cube.s) owners)
    (matched : (Routed.encode owners q).declaration=decl) :
    ∀ c : Fin task.cube.cells, (task.cube.receivingOwner frame (decl).1 R input(site) c.val).val =
      routedOwnerWord task.cube owners label q c.val := by
  intro c
  have choice : Routed.trueDeclaration task.cube.b task.cube.s q.1=decl := matched
  have actual := congrArg Fin.val (site.receipt.owners c)
  change (task.cube.receivingOwner (pub 0).val (decl).1 R input(site) c.val).val =
    (if hc : c.val<task.cube.cells then group (label ⟨c.val,hc⟩ (decl).1) else 0).val at actual
  simp only [dite_eq_left c.isLt,Fin.eta] at actual
  have number := congrArg (fun d' : LengthDeclaration task.cube.n task.cube.header.d =>
    (TeamNative.owner R (declarationWeight task.cube.header.blocks task.cube.b task.cube.K task.cube.h
      d' label recv amount) (label c d'.1).val).val) choice
  change (owners q.1 (label c (chosen task.cube.b task.cube.s q.1))).val =
    (group (label c (decl).1)).val at number
  have atFrame := congrArg (fun j : ℕ => (task.cube.receivingOwner j (decl).1 R input(site) c.val).val) site.origin.symm
  exact atFrame.trans (actual.trans (number.symm.trans (routedOwnerWord_at task.cube owners label q c).symm))

/-- Both the chosen original-cell owners and the pre-writer geometry come
from the very same individual returned label run. Only the advertised
length declaration is compared with the recovered selector choices. -/
theorem CandidateSite.returned_route_entry (site : siteType) (q : NativeAssignments.Routed (b:=task.cube.b) (s:=task.cube.s) owners)
    (matched : (Routed.encode owners q).declaration=decl)
    (old : Fin 81 → Word w) (origin edges cells pinned subtotal : ℕ)
    (signed : site.old=routingExtension (task.extension pinned f.team subtotal old) D origin edges cells) :
    NativeEntry task.cube frame site.control (decl).1 R input(site) prior(site) entry(site) ∧
    ∀ c : Fin task.cube.cells, (task.cube.receivingOwner frame (decl).1 R input(site) c.val).val =
      routedOwnerWord task.cube owners label q c.val := by
  have boot := site.input
  rw [signed] at boot
  have native := site.receipt.native_entry task site.placement f old origin edges cells pinned subtotal site.fresh
    site.gates site.outputs site.width site.off site.ell site.control site.profile site.claims site.pad raw site.actual boot
  rw [site.origin] at native
  exact ⟨native,site.returned_route_owners task raw recv amount label q matched⟩

open FiniteEvaluator Packing.BottomReports Packing.RoutingOutputs DiagonalTallyCellReports

/-- Make the original team's single opened report on its own successful
owned return. Both publications and the chosen receiver refer to the
candidate obtained on this branch of the physical scheduler. -/
noncomputable def CandidateSite.openedReportOnRoute (site : siteType)
    (q : NativeAssignments.Routed (b:=task.cube.b) (s:=task.cube.s) owners)
    (matched : (Routed.encode owners q).declaration=decl)
    (old : Fin 81 → Word w) (origin ports pinned subtotal : ℕ)
    (signed : site.old=routingExtension (task.extension pinned f.team subtotal old) D origin task.cube.cables task.cube.cells)
    (u : Fin (R+1)) {J bitCount : ℕ} (home : Fin J → Fin task.cube.cells)
    (header : Fin J → BundleHeader) (body factors : Fin J → List CellSparse.Factor)
    (supply wire : ℕ → ℕ) (bank : Fin J → ℕ → Bool)
    (counts : ℕ → Fin task.p.report.gadgets → Fin task.p.report.countWidth → Bool)
    {regs : Bank w} {before : Memory w}
    (owned : Returns (TeamRows.ownedGroups task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s) pub mac regs before) :
    let table := bases origin task.cube.cables task.cube.cells J
    let ctl := controlsBase origin task.cube.cables task.cube.cells J ports
    let openInputs := task.openInputs u.val frame table.ends ctl table.livePairs ports J bitCount home header
    site.control=ctl →
    FrozenControlEntry task openInputs frame (pub 0).val ctl table.ends w (fun c => supply c.val)
      entry(site) (readings owned.val.2.2) →
    task.OpenRoom frame table.ends ctl table.livePairs ports J (2^bitCount) w →
    (∀ c : Fin task.cube.cells,
      prior(site) (table.ends+2*task.cube.cables+c.val)=supply c.val ∧
        prior(site) (table.livePairs+2*ports+c.val)=wire c.val) →
    SignedTaskArena.SingleOpenedReport task u frame origin ports home header body factors
      (routedOwnerWord task.cube owners label q) supply wire w := by
  intro table ctl openInputs controlBase control room widths
  have recovered := site.returned_route_entry task raw recv amount label q matched old origin
    task.cube.cables task.cube.cells pinned subtotal signed
  have native : NativeEntry task.cube frame ctl (decl).1 R input(site) prior(site) entry(site) :=
    controlBase ▸ recovered.1
  exact ⟨bitCount,input(site),prior(site),entry(site),readings owned.val.2.2,(decl).1,bank,counts,native,
    ⟨control.retained.primary,fun i hi s₁ s₂ => (control.retained.lower i hi s₁ s₂).trans (native.low i hi),
      control.retained.tables⟩,control.placement,room,recovered.2,widths⟩

end RoutingISA.Evaluator.SignedPrep

namespace RoutingISA.SignedTaskArena

open Packing Packing.BottomReports DiagonalTallyCellReports

variable {t : Layout} {R J frame origin ports w : ℕ} {u : Fin (R+1)}
    {home : Fin J → Fin t.cube.cells} {header : Fin J → BundleHeader}
    {body factors : Fin J → List CellSparse.Factor} {who supply wire : ℕ → ℕ}

/-- The native report reads only original finite cell numbers. It can be
stated with the selected source's owner function whenever those words
agree on that finite interval. -/
def SingleOpenedReport.reowner
    (o : SingleOpenedReport t u frame origin ports home header body factors who supply wire w) (next : ℕ → ℕ)
    (agree : ∀ c : Fin t.cube.cells, who c.val=next c.val) :
    SingleOpenedReport t u frame origin ports home header body factors next supply wire w :=
  { o with selected := fun c => (o.selected c).trans (agree c) }

/-- Reindexing the source owner preserves the visited rows, including
the sampled header counts and each bundle's original physical slots. -/
theorem SingleOpenedReport.reowner_cells
    (o : SingleOpenedReport t u frame origin ports home header body factors who supply wire w) (next : ℕ → ℕ)
    (agree : ∀ c : Fin t.cube.cells, who c.val=next c.val) : (o.reowner next agree).cells=o.cells := rfl

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCandidateOpenedMemory.lean
section

/-! # The original emitted packet on the actual control return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.GroupWeights Cube.LabelIndex Cube.Tally
open CubeHeaderInstall CubeArena TeamContraction TeamContraction.JointHeader LocalRow Transmission
open VPVNP.BurstRAM
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open scoped Classical

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {D₀ : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {mem : Memory w}
    {initialBase receivingBase : ℕ} {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {I : Type*} [Fintype I] {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {representative : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
local_atom "dec" => Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
  (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j))
variable (site : CandidateSite (X:=X) t.cube D₀ pp lp raw representative
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receivingBase pins fields f guess pub mac reg mem resides keyID sizes N cell recv size)
    {origin : ℕ}
local_atom "frame" => (pub 0).val
local_atom "table" => bases origin t.cube.cables t.cube.cells D₀.entries
local_atom "ctl" => controlsBase origin t.cube.cables t.cube.cells D₀.entries (D₀.teams*D₀.sites)
variable (team : Fin (R+1)) (host : Fin D₀.entries → Fin t.cube.cells) (source : Fin D₀.entries → ReportBundle)
    {b gap : ℕ} {ownedPub : Arg → Word w} {ownedMac : TeamOpcode.Macros w 8} {ownedReg : Bank w} {out : Memory w}
local_atom "prog" => t.openInputs team.val frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites)
  D₀.entries b host (ReportBundle.header ∘ source)
local_atom "pre" => t.controlRows team.val frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites)
local_atom "groups" => t.bundleLayout frame ctl D₀.entries

omit [Fintype P] [Fintype A] in
/-- Before any report bits are chosen, the real control return has both the
published report-cell images and unchanged original packet words above its
control table. Those words include the sorted descriptors and their ranks. -/
theorem CandidateSite.opened_original_packet
    {supplied : Fin t.cube.cells → ℕ}
    (control : FrozenControlEntry t prog frame (ownedPub 0).val ctl (Bases.ends table) w supplied
      (readings site.receipt.history.dataInput) (readings out))
    (place : (privateLayout frame origin t.cube.cables t.cube.cells D₀.entries D₀.description gap).Image
      (readings site.geometry) D₀.entries (readings site.middle))
    (lo : frame+112≤receivingBase) (storage : receivingBase+7*D₀.candidates≤origin)
    (advance : Returns SignedPrep.controls ownedPub ownedMac ownedReg out) :
    readings advance.val.2.2=(pre).published (grouped groups host source (OpenSuffix.hostImage frame (readings out))) ∧
    ∀ j, ctl+37≤j → j<t.cube.header.header → readings advance.val.2.2 j=readings site.geometry j := by
  have image := (OpenSuffix.control_return_facts prog control.ready advance).2.2.2
  change readings advance.val.2.2=(pre).published (grouped groups host source (OpenSuffix.hostImage (ownedPub 0).val (readings out))) at image
  rw [control.frame] at image
  refine ⟨image,?_⟩
  have stable : CubeAllocation.HostRetention t.cube frame (readings site.published.val.2.2)
      (readings site.receipt.history.dataInput) (readings out) :=
    ⟨control.retained.primary,fun j below ne₁ ne₂ =>
      (control.retained.lower j below ne₁ ne₂).trans (congrArg Fin.val (site.receipt.done.low j below)),
      control.retained.tables⟩
  have start : CubeAllocation.HostRetention t.cube (readings ownedPub 0)
      (readings (Packing.Directory.ISA.publish site.middle (readings ownedPub 0) receivingBase (D₀.directory pp lp)))
      (readings site.receipt.history.dataInput) (readings out) := by
    change CubeAllocation.HostRetention t.cube (ownedPub 0).val
      (readings (Packing.Directory.ISA.publish site.middle (ownedPub 0).val receivingBase (D₀.directory pp lp)))
      (readings site.receipt.history.dataInput) (readings out)
    rw [control.frame,←site.actual]
    exact stable
  have width : receivingBase+7*(D₀.directory pp lp).length≤origin :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left 7 (D₀.directory_length_le pp lp)) _).trans storage
  intro j after below
  have head : readings ownedPub 0=(pub 0).val := control.frame
  exact opened_body_from_geometry (sa:=t) (team:=team.val) (offsets:=(Bases.ends table)) («ctl»:=ctl)
    (live:=(Bases.livePairs table)) (ports:=D₀.teams*D₀.sites) (b:=b) host (ReportBundle.header ∘ source)
    (pub:=ownedPub) (mac:=ownedMac) (s:=ownedReg) (entry:=out) (origin:=origin)
    (cables:=t.cube.cables) (cells:=t.cube.cells) (entries:=D₀.entries) (rect:=D₀.teams*D₀.sites)
    (desc:=D₀.description) (gap:=gap) (next:=receivingBase) (geometry:=site.geometry) (placed:=site.middle)
    (D₀.directory pp lp) (by simpa only [head] using place) (by simpa only [head] using lo)
    width start advance (by simpa only [head,control.frame] using control.ready)
    (by simpa only [head] using control.placement) rfl j after below

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end
