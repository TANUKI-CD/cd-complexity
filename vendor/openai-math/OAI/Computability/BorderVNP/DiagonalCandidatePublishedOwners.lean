-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.DiagonalCalendarPhysicalLookup
import OAI.Computability.BorderVNP.DiagonalSelectedLookupProjections
import OAI.Computability.BorderVNP.DiagonalCalendarPublishedPin
import OAI.Computability.BorderVNP.DiagonalCalendarSourceViewOnInputs
import OAI.Computability.BorderVNP.DiagonalCalendarFundedReportIntervals
import OAI.Computability.BorderVNP.DiagonalCanonicalCandidateReplay
import OAI.Computability.BorderVNP.PackedBundleHeaderCableTransport
import OAI.Computability.BorderVNP.DiagonalSignedDictionaryRoom
import OAI.Computability.BorderVNP.DiagonalCandidateOpenedMemory
import OAI.Computability.BorderVNP.DiagonalCalendarPlannerTask
import OAI.Computability.BorderVNP.DiagonalCalendarMeanPairCapacity
import OAI.Computability.BorderVNP.DiagonalChargedPostProjection
import OAI.Computability.BorderVNP.DiagonalFrozenCutHeader
import OAI.Computability.BorderVNP.DiagonalSignedCalibratedWriters
import OAI.Computability.BorderVNP.DiagonalReturnedWriterReportFrame
import OAI.Computability.BorderVNP.DiagonalPinnedIssuedReportFrame
import OAI.Computability.BorderVNP.DiagonalSignedDemandPacket
import OAI.Computability.BorderVNP.DiagonalSourcePhysicalReportCursor

set_option cleanup.letToHave false
set_option Elab.async true

-- OAI/Computability/BorderVNP/DiagonalCalendarLookupPacketLabels.lean
section

/-! # The packet labels on the physical calendar lookup -/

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

variable (oper : FrozenExecutionAt cube b φ q adv c charge header (hm:=hm) (l+1)) (qpos : 1 ≤ Q)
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
local_atom "located₁" => cal.locatedGateTable oper.grid qpos position (initial₁)
local_atom "plan₁" => cal.seed.choose
local_atom "W₁" => cal.frozenWitness
local_atom "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local_atom "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local_atom "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local_atom "number₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local_atom "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local_atom "x₁" => fun _ : Unit => false

local_atom "selectedTask" => cal.frozenTask oper.grid qpos position chart reader chargeFit
local_atom "selectedSites" => cal.frozenSites oper.grid qpos position chart reader chargeFit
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

local_atom "hold₁" => cal.frozenRouteBlock chart reader chargeFit
local_atom "bounds₁" => cal.frozenSpliceBounds oper.grid
local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local notation3 (prettyPrint := false) "codec(" v ")" => ((plan₁).compiled.machine.nativeCode (leaf(v))
   geoSeed x₁ rfl widths₁ slots₁ fit₁).toEmbedding.trans (Function.Embedding.subtype _)
local_atom "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local_atom "qdim" => pairedTableParameters (l+1) size₁+Fintype.card identifiers

local notation3 (prettyPrint := false) "fullPin" h => (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode h

open JointHeader Routing RoutingISA.Evaluator.SignedPrep CellEntries
local_atom "planner₁" => cal.frozenPlannerTask oper.grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "elig(" vs "," hist ")" =>
  (plan₁).signedBroadcastAllowed prog₁ (geo₁).fits W₁ position tag₁ sites₁ edges₁ ports₁ vs
    ((geoSeed).eval x₁) (leaf(vs)).property free₁ oper.grid.count (bounds₁).2.1 hist cube scales.α ξ₁
    (bounds₁).1 (geo₁).literalSize (bounds₁).2.2 number₁ (selectedTask).p arenaBase cap₁

local notation3 (prettyPrint := false) "packet(" vs "," hist ")" =>
  (plan₁).signedPackets oper.grid.count tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ vs
    ((geoSeed).eval x₁) (leaf(vs)).property cube scales.α ξ₁ (bounds₁).1
    (geo₁).literalSize (bounds₁).2.2 (bounds₁).2.1 number₁ (selectedTask).p.privateGap hist
attribute [local irreducible] Cube.Physical.meanPackedLabel Fintype.card Finset.univ
set_option cleanup.letToHave false in
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 12000 in
/-- Agreement of the semantic packet and the writer on this physical header. -/
def SignedCalendarAt.HeaderWriterLabelAt
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F) (hist : history(values))
    (p : PositiveFields cap₁ (selectedTask).cube.n (selectedTask).cube.header.d (selectedTask).cube.header.cap
      (R₁+1) (selectedTask).dim (b.physical.tally (l+1))) (encoded : (codec(values)) hist=p.profile)
    (fixed : Routing.Block (R₁+1)) (live rawPin : Fin pins₁ → Bool)
    (valid : RoutingISA.LocalRow.declarationInRange p.cube) (allowed : (elig(values,hist)) p.cube) : Prop :=
  let lookup := cal.frozenHeaderLookup oper qpos position chart reader chargeFit values hist p encoded fixed live rawPin valid allowed
  (packet(values,hist)).label = (writerLabelOfSelected% lookup)

set_option cleanup.letToHave false in
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 12000 in
/-- The physical writer reads exactly the labels of the selected signed packet. -/
theorem SignedCalendarAt.frozenHeaderWriterLabels
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F) (hist : history(values))
    (p : PositiveFields cap₁ (selectedTask).cube.n (selectedTask).cube.header.d (selectedTask).cube.header.cap
      (R₁+1) (selectedTask).dim (b.physical.tally (l+1))) (encoded : (codec(values)) hist=p.profile)
    (fixed : Routing.Block (R₁+1)) (live rawPin : Fin pins₁ → Bool)
    (valid : RoutingISA.LocalRow.declarationInRange p.cube) (allowed : (elig(values,hist)) p.cube) :
    cal.HeaderWriterLabelAt oper qpos position chart reader chargeFit values hist p encoded fixed live rawPin valid allowed := by
  unfold SignedCalendarAt.HeaderWriterLabelAt
  exact cal.frozenWriter_packetLabel oper.grid qpos position chart reader chargeFit values hist
    (cal.frozenWriterDestinations oper.grid qpos position chart reader chargeFit oper.routing)

set_option cleanup.letToHave false in
set_option maxHeartbeats 2200000 in
/-- Read the packet labels on the header of this issued column. -/
noncomputable def SignedCalendarAt.LookupWriterLabels
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool)
    (raw : CheckedBroadcast (planner₁).cube) (allowed : (elig(values,hist)) raw.val) : Prop :=
  let p : PositiveFields cap₁ (selectedTask).cube.n (selectedTask).cube.header.d (selectedTask).cube.header.cap
    (R₁+1) (selectedTask).dim (b.physical.tally (l+1)) := ⟨(codec(values)) hist,raw.val,claim⟩
  cal.HeaderWriterLabelAt oper qpos position chart reader chargeFit values hist p rfl hold₁
    (fullPin h) i raw.property allowed

set_option cleanup.letToHave false in
set_option maxHeartbeats 2200000 in
/-- Packet-label agreement at the live pin, claimed subtotal and chosen declaration. -/
theorem SignedCalendarAt.frozenLookup_packetLabel
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool)
    (raw : CheckedBroadcast (planner₁).cube) (allowed : (elig(values,hist)) raw.val) :
    cal.LookupWriterLabels oper qpos position chart reader chargeFit values h i hist claim raw allowed := by
  unfold SignedCalendarAt.LookupWriterLabels
  let p : PositiveFields cap₁ (selectedTask).cube.n (selectedTask).cube.header.d (selectedTask).cube.header.cap
    (R₁+1) (selectedTask).dim (b.physical.tally (l+1)) := ⟨(codec(values)) hist,raw.val,claim⟩
  exact cal.frozenHeaderWriterLabels oper qpos position chart reader chargeFit values hist p rfl hold₁
    (fullPin h) i raw.property allowed

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarPlannerLookup.lean
section

/-! # Reports and packet labels on the actual selected calendar frame -/

namespace OAI
namespace Computability
namespace BorderVNP



end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedReplayReportSources.lean
section

/-! # Source-side report widths and intervals for the actual replay bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open Packing.BottomReports

/-- The report tail uses the number of real copies, independently of the
bits read from their banks. Its quarter-power bound pays the square gap. -/
theorem physicalBankCharge {J : Type} (rows : List J) (header : J → BundleHeader)
    (body factors : J → List CellSparse.Factor) (bank : J → ℕ → Bool) (k g w supplied : ℕ)
    (bound : supplied+(g*w+weightedCopies (rows.map fun j =>
      physicalBundle (header j) (body j) (factors j) (fun _ => false))) ≤ TeamScales.width (k+1) (1/4)) :
    g*w+weightedCopies (rows.map fun j => physicalBundle (header j) (body j) (factors j) (bank j)) ≤ (k+1)^2 := by
  have eq : weightedCopies (rows.map fun j => physicalBundle (header j) (body j) (factors j) (bank j)) =
      weightedCopies (rows.map fun j => physicalBundle (header j) (body j) (factors j) (fun _ => false)) := by
    simp only [weightedCopies,List.map_map,Function.comp_def]
    rfl
  have quarter : TeamScales.width (k+1) (1/4) ≤ k+1 := Nat.floor_le_of_le (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k) : (1:ℝ) ≤ ((k+1:ℕ):ℝ)) (by norm_num : (1/4:ℝ) ≤ 1))
  exact (Nat.add_le_add_left eq.le _).trans ((Nat.le_add_left _ _).trans
    (bound.trans (quarter.trans (Nat.le_self_pow (by decide) _))))

end DiagonalTallyCellReports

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

variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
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
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
local_atom "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local_atom "net" => EnrichedTape.network (pins := pins) p fit position free count M leaf rfl q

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

local notation3 (prettyPrint := false) "atReport(" f ")" => f
  (D:=D) (m:=m) (K:=K) (Gadget:=Gadget) (e:=e) (S:=S) (R:=R) (r:=r) (pins:=pins)
  (link:=link) (k:=k) (d:=d) (a:=a) (regs:=regs) (rw:=rw) (ec:=ec) (width:=width) (s:=s)
  (copies:=copies) (T:=T) (header:=header) (work:=work) (order:=order) (ns:=ns) (ne:=ne) (np:=np)
  (F:=F) (cells:=cells)
local_atom "B" => atReport(signedCoreDirectory) plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap

variable (arenaBase profileBits : ℕ)
local_atom "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local_atom "home" => fun j : Fin (deliveries).entries => (B).cell (original j)
local_atom "charges" => placedSize net (B).programs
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

open Packing.BottomReports CellSparse DiagonalTallyCellReports
open scoped BigOperators
attribute [local irreducible] Nat.clog UniversalMachine.programPrefix TeamTapeInput.digits VPVNP.BurstRAM.wordBits
set_option autoImplicit false
local_atom "hdr" => fun j : Fin (deliveries).entries =>
  W.seedUseHeader position ((bundleIdx j).2) (sourceSlot j) (boxStart j) copies
local_atom "stored" => fun j : Fin (deliveries).entries =>
  W.seedStored position code sites edges ports ch gp ((bundleIdx j).2)
local_atom "nativeFactors" => fun j : Fin (deliveries).entries =>
  W.nativeFactors position code sites edges ports ((bundleIdx j).2)

local notation3 (prettyPrint := false) "bankBundle(" bank "," j ")" =>
  physicalBundle (hdr (j)) (stored (j)) (nativeFactors (j)) ((bank) (j))
local_atom "core" => fun j : Fin (deliveries).entries =>
  W.seedCoreBundle position code sites edges ports ((bundleIdx j).2) (sourceSlot j) (boxStart j) copies

/-- The bundle constructed by the report continuation reads the selected
bank at the genuine work base of each original copy. -/
theorem signedReplay_bundle (bank : Fin (deliveries).entries → ℕ → Bool) (j : Fin (deliveries).entries) :
    bankBundle(bank,j) =
      W.seedUseBundle position code sites edges ports ch gp ((bundleIdx j).2) (sourceSlot j) (boxStart j)
        copies (bank j) := rfl

/-- The frozen task's supplement, mark and use reserves hold on arbitrary
returned banks, including different banks on each processing team. -/
theorem signedReplay_inventory {extra exponent dlog Q A B₀ depthIndex H reserve ceiling outputs field : ℕ}
    {scale : EpochScales S (cube.pred+1) extra}
    (sched : JointSchedule.{0} scale (exponent+1) dlog Q A B₀ depthIndex)
    (initial : TeamContraction.ProcessorSlots.StartupArena) (dirs : SignedTaskArena.GeometryDirectories)
    (length : r=stretch sched.ρ (k+1)) (chart : CoverScale.initialDepth (Cube D) r (k+1)=d+1)
    (history : T=epochs scale.τ (k+1)) (team : R=sched.physical.teamsPred (k+1))
    (bank : Fin (R+1) → Fin (deliveries).entries → ℕ → Bool) (u : Fin (R+1)) :
    let sa := sched.frozenSignedTask cube (k+1) k s H initial deliveries reserve ceiling outputs field dirs
    (∀ c : Fin cells, supplementWords ((BundleDirectory.sourceRows home c.val).map (fun j => bankBundle(bank u,j))) ≤
      sa.p.report.supplementStride) ∧
      (∀ j, (bankBundle(bank u,j)).positions.length ≤ sa.p.report.marked) ∧
      (∑ j, (bankBundle(bank u,j)).useCount) = sa.p.report.uses := by
  let orig := (bundleIdx).trans (Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2)))
  exact sched.frozenReportBundle_room cube (copies:=copies) W position orig code sites edges ports ch gp
    sourceSlot boxStart (bank u) initial deliveries H reserve ceiling outputs field dirs length chart
    (by rw [history]; rfl) (count.trans (congrArg (·+1) team)) home

variable (frame origin : Fin (R+1) → ℕ)
local_atom "reportSource" => atReport(signedReportSources) plan p fit W position code sites edges ports table
  words good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin

section
attribute [local irreducible] BundleDirectory.sourceRows Finset.univ
include frame origin in
/-- The private report gap covers the exact unary uses of this original
directory on every possible returned bank. -/
theorem signedReplay_charge {word exponent : ℕ} (hm : 0 < m)
    (paid : FrozenIntervalBudget S (k+1) r d T copies header link word exponent parameters)
    (dictionary : ∀ t, num (pos t) ≤ parameters.report.gadgets-1)
    (v : Routed (b:=cube.b) (s:=cube.width) (B).owners)
    (bank : Fin (R+1) → Fin (deliveries).entries → ℕ → Bool) (u : Fin (R+1)) (c : Fin cells) :
    parameters.report.gadgets*parameters.report.countWidth+
      weightedCopies ((BundleDirectory.sourceRows home c.val).map (fun j => bankBundle(bank u,j))) ≤ parameters.privateGap := by
  have size := atReport(signedReceivedRows_supply) (level:=TeamScales.width (k+1) (1/5)) (limit:=(logWidth r (k+1)+1)^exponent) plan p fit W position code sites edges ports table words good seeds free count
    pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin hm paid.batch paid.short
    paid.gadgets dictionary v paid.scale c
  exact (physicalBankCharge (BundleDirectory.sourceRows home c.val) hdr stored nativeFactors (bank u) k
    parameters.report.gadgets parameters.report.countWidth (suppliedSize net (B).cell c) size).trans paid.gap.symm.le

end

/-- Supplied wires and the report gap fit in the physical receive bank of
every cell at the same length that pays for the original descriptions. -/
theorem signedReplay_allocation {word exponent : ℕ} (loads : plan.SewnCellLoads count link)
    (paid : FrozenIntervalBudget S (k+1) r d T copies header link word exponent parameters) (c : Fin cells) :
    suppliedSize net (B).cell c+parameters.privateGap ≤ (arena).cellStride := by
  have supplied := plan.supplied_width_on_source_words p fit W position code sites edges ports table words good
    free count loads q number
  have cap := paid.storage (fun _ => c) c parameters.privateGap (suppliedSize net (B).cell c) paid.gap.le (supplied c)
  exact (Nat.le_add_right _ _).trans cap

/-- Typed original report rows and every original descriptor interval fit
the selected physical word and stride, before any private use bits are read. -/
theorem signedReplay_sourceRoom {word exponent : ℕ} (hm : 0 < m) (loads : plan.SewnCellLoads count link)
    (paid : FrozenIntervalBudget S (k+1) r d T copies header link word exponent parameters)
    (dictionary : ∀ t, num (pos t) ≤ parameters.report.gadgets-1)
    (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (u : Fin (R+1)) :
    SiteIntervals ((reportSource).cells v u) (deliveries).description (arena).cellStride ∧
      ∀ c∈(reportSource).cells v u, c.privateWires+c.supplied+c.tailWidth<2^word := by
  let owner := fun i : Fin (B).siteRows => if h : ∃ a, (B).siteID a=i then ((B).cell h.choose).val else 0
  have agrees (a) : owner ((B).siteID a)=((B).cell a).val := by
    have present : ∃ z, (B).siteID z=(B).siteID a := ⟨a,rfl⟩
    rw [show owner ((B).siteID a)=((B).cell present.choose).val by dsimp only [owner]; rw [dite_eq_left present]]
    exact congrArg (fun z => ((B).cell z).val) ((B).siteID.injective present.choose_spec)
  have bound := plan.signedReceivedRows_bounds p fit W position code sites edges ports table words good seeds free count
    pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin
    hm paid.batch paid.short paid.gadgets dictionary v owner agrees paid.scale
  have supplied := plan.supplied_width_on_source_words p fit W position code sites edges ports table words good free count loads q number
  exact plan.signedReportIntervals p fit W position code sites edges ports table words good seeds free count pos num hp q
    cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v u original core
    (fun c => BundleDirectory.sourceRows home c.val) owner bound paid.batch le_rfl le_rfl paid.word paid.gap
    (TeamScales.width (k+1) (1/5)) supplied (fun f c g x hg hx => paid.storage f c g x hg hx)

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedCandidateReportCapacity.lean
section

/-! # The selected replay's native report capacity at the original frozen layout -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

/-- The allocated descriptor base and parameter count are readable as machine words
whenever the end of the actual residue reader fits. -/
theorem Layout.reportCapacityAddresses (t : Layout) {w a k l : ℕ}
    (fit : t.endAddress w a k l < 2^w) : t.after.descriptors < 2^w ∧ t.p.parameters < 2^w := by
  have localEnd : t.after.localBase ≤ t.endAddress w a k l := by
    dsimp only [Layout.endAddress,Layout.entry,DiagonalResidueRAM.gateBase,Layout.valuation,Layout.tallyBits]
    omega
  have address : t.after.descriptors ≤ t.after.localBase := by
    unfold DiagonalTallyAllocation.AfterTasks.localBase DiagonalTallyAllocation.AfterTasks.fresh
    omega
  exact ⟨address.trans_lt (localEnd.trans_lt fit),
    (Nat.le_add_right t.p.parameters t.p.report.gadgets).trans_lt (t.finish_word_room fit).2.1⟩

end RoutingISA.SignedTaskArena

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

variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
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
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
local_atom "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local_atom "net" => EnrichedTape.network (pins := pins) p fit position free count M leaf rfl q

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

local notation3 (prettyPrint := false) "atReport(" f ")" => f
  (D:=D) (m:=m) (K:=K) (Gadget:=Gadget) (e:=e) (S:=S) (R:=R) (r:=r) (pins:=pins)
  (link:=link) (k:=k) (d:=d) (a:=a) (regs:=regs) (rw:=rw) (ec:=ec) (width:=width) (s:=s)
  (copies:=copies) (T:=T) (header:=header) (work:=work) (order:=order) (ns:=ns) (ne:=ne) (np:=np)
  (F:=F) (cells:=cells)
local_atom "B" => atReport(signedCoreDirectory) plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap

variable (arenaBase profileBits : ℕ)
local_atom "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local_atom "home" => fun j : Fin (deliveries).entries => (B).cell (original j)
local_atom "charges" => placedSize net (B).programs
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

open Packing.BottomReports CellSparse DiagonalTallyCellReports
open scoped BigOperators
attribute [local irreducible] Nat.clog UniversalMachine.programPrefix TeamTapeInput.digits VPVNP.BurstRAM.wordBits
set_option autoImplicit false
local_atom "hdr" => fun j : Fin (deliveries).entries =>
  W.seedUseHeader position ((bundleIdx j).2) (sourceSlot j) (boxStart j) copies
local_atom "stored" => fun j : Fin (deliveries).entries =>
  W.seedStored position code sites edges ports ch gp ((bundleIdx j).2)
local_atom "nativeFactors" => fun j : Fin (deliveries).entries =>
  W.nativeFactors position code sites edges ports ((bundleIdx j).2)

open RoutingISA.Transmission RoutingISA.LocalRow TeamContraction.JointHeader VPVNP.BurstRAM CellAddressPhysical CellAddressCircuit
open BorderVNP.Cube
local_atom "task" => SignedTaskArena.Layout.mk arena (cube.cubeID e) parameters
local_atom "allRows" => calibrated G₀ lit order position W code sites edges ports table words good
local_atom "demandRows" => RoutingOutputs.NativeDemands.rows net cell edge port deliveries original live gap
local_atom "recv" => RoutingOutputs.NativeDemands.receiver net cell edge port deliveries original live gap (allRows).choose
local_atom "weight" => fun i : Fin (demandRows).length => (demandRows)[i.val].width
local notation3 (prettyPrint := false) "decl(" w ")" => Prod.mk
  (Fin.ofNat ((arena).n+1) (readCode ((arena).n+1) (w).1))
  (fun (a : Sym2 (Fin (arena).header.d)) (i : Fin ((arena).n+1)) =>
    readCode ((arena).header.cap+1) ((w).2 a i))
local_atom "reportEdgeEq" =>
  (atReport(signedReportArena_cables) plan p fit W position code sites edges ports table words good seeds free count
    pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits).symm
local notation3 (prettyPrint := false) "selected(" f ")" =>
  atReport(f) plan p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
      calibrated lit hd number parameters arenaBase profileBits

/-- The selected history's charge, supplement, mark and use counts fit for any bank assignment.
The source intervals apply to every later routed selector, while the current selector
supplies the selected schedule's charged gap. -/
noncomputable def signedCandidateReportCapacity
    {mw cb lb polyWord X : ℕ} {σ : Type}
    {pp lp : ℕ → ℕ × ℕ} {representative : ℕ → Fin (R+1)} {group : Fin (arena).header.d → Fin (R+1)}
    {initialBase receiving : ℕ} {pinSites : Fin (R+1) → Pins.Layout}
    {inputFields : (u : Fin (R+1)) → Pins.ProcessorFields (pinSites u)}
    {broadcastFrame : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool}
    {pub : Fin (R+1) → Arg → Word mw} {mac : Fin (R+1) → TeamOpcode.Macros mw 8}
    {reg : Fin (R+1) → Bank mw} {mem : Fin (R+1) → Memory mw}
    {I : Type*} [Fintype I] {resides : I → Fin cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    (raw : Broadcast (arena).n (arena).header.d (arena).header.cap)
    (site : ∀ u, CandidateSite (X:=X) arena deliveries pp lp raw representative (decl(raw)) group initialBase receiving
      (pinSites u) (inputFields u) (broadcastFrame u) (guess u) (pub u) (mac u) (reg u) (mem u)
      resides keyID sizes net cell recv weight)
    (origin : Fin (R+1) → ℕ) (geom : Fields (B).siteRows (B).edgeRows (B).portRows cells cb lb polyWord σ)
    (input : Fin (R+1) → σ → Bool) (bank : Fin (R+1) → Fin (deliveries).entries → ℕ → Bool)
    {extra exponent budgetExp dlog Q A B₀ depthIndex H reserve ceiling outputs field : ℕ}
    {scale : EpochScales S (cube.pred+1) extra}
    (sched : JointSchedule.{0} scale (exponent+1) dlog Q A B₀ depthIndex)
    (initial : TeamContraction.ProcessorSlots.StartupArena) (dirs : SignedTaskArena.GeometryDirectories)
    (length : r=stretch sched.ρ (k+1)) (chart : CoverScale.initialDepth (Cube D) r (k+1)=d+1)
    (history : T=epochs scale.τ (k+1)) (team : R=sched.physical.teamsPred (k+1))
    (sameParameters : parameters =
      (sched.frozenSignedTask cube (k+1) k s H initial deliveries reserve ceiling outputs field dirs).p)
    (hm : 0 < «m») (loads : plan.SewnCellLoads count link)
    (paid : FrozenIntervalBudget S (k+1) r d T copies header link mw budgetExp parameters)
    (dictionary : ∀ t, num (pos t) ≤ parameters.report.gadgets-1)
    (v : Routed (b:=cube.b) (s:=cube.width) (B).owners)
    (inRange : declarationInRange raw)
    (geometryRep : ∀ u, Packing.CellAddressPhysical.Represents net cell charges (B).siteID (B).edgeID (B).portID geom (input u))
    (codes : ∀ c, (geom.cells c).val=c.val)
    (fieldWidths : ∀ c, guessedSize net cell c+siteSize net cell c charges+suppliedSize net cell c<2^polyWord)
    (wordFit : polyWord ≤ mw) (scanner : parameters.siteWidth ≤ mw ∧ parameters.siteWidth+parameters.bodyCap<2^mw)
    {query guesses gates : ℕ} (endFits : (task).endAddress mw query guesses gates<2^mw) :
    CandidateReportCapacity net task cell recv weight raw site origin
      (fun a => ((B).programs a).program) (B).siteID ((B).edgeID.trans (finCongr reportEdgeEq).toEmbedding)
      (B).portID (geom.castRect rfl reportEdgeEq) home hdr stored nativeFactors bank (B).slot
      (x:=input) («gap»:=parameters.privateGap) := by
  have inventory (u : Fin (R+1)) := signedReplay_inventory (H:=H) (reserve:=reserve) (ceiling:=ceiling)
    (outputs:=outputs) (field:=field) plan p fit W position code sites edges ports table words good seeds free count
    pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits sched initial dirs length chart history team bank u
  let frame := fun u : Fin (R+1) => (pub u 0).val
  have addr := (task).reportCapacityAddresses endFits
  exact {
    descFit := addr.1
    paramFit := addr.2
    range := inRange
    «net» := fun u => (geometryRep u).castCables reportEdgeEq
    codes := fun c => (congrArg (fun e => (e c).val) (Fields.castRect_cells (F:=geom) reportEdgeEq)).trans (codes c)
    widths := fieldWidths
    fit := wordFit
    allocation := selected(signedReplay_allocation) loads paid
    charge := selected(signedReplay_charge) frame origin hm paid dictionary v bank
    supp := fun u c => ((inventory u).1 c).trans (congrArg (fun p : SignedTaskArena.Parameters => p.report.supplementStride) sameParameters).symm.le
    marked := fun u j => ((inventory u).2.1 j).trans (congrArg (fun p : SignedTaskArena.Parameters => p.report.marked) sameParameters).symm.le
    uses := fun u => ((inventory u).2.2.trans (congrArg (fun p : SignedTaskArena.Parameters => p.report.uses) sameParameters).symm).le
    siteWidth := scanner.1
    bodyFit := scanner.2
    a := query
    k := guesses
    l := gates
    endFit := endFits
    sourceRoom := selected(signedReplay_sourceRoom) frame origin hm loads paid dictionary
  }

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedReplayReportCapacity.lean
section

/-! # Capacity at the selected replay test before specializing the calendar -/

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

variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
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
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
local_atom "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local_atom "net" => EnrichedTape.network (pins := pins) p fit position free count M leaf rfl q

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

local notation3 (prettyPrint := false) "atReport(" f ")" => f
  (D:=D) (m:=m) (K:=K) (Gadget:=Gadget) (e:=e) (S:=S) (R:=R) (r:=r) (pins:=pins)
  (link:=link) (k:=k) (d:=d) (a:=a) (regs:=regs) (rw:=rw) (ec:=ec) (width:=width) (s:=s)
  (copies:=copies) (T:=T) (header:=header) (work:=work) (order:=order) (ns:=ns) (ne:=ne) (np:=np)
  (F:=F) (cells:=cells)
local_atom "B" => atReport(signedCoreDirectory) plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap

variable (arenaBase profileBits : ℕ)
local_atom "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local_atom "home" => fun j : Fin (deliveries).entries => (B).cell (original j)
local_atom "charges" => placedSize net (B).programs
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

open Packing.BottomReports CellSparse DiagonalTallyCellReports
open scoped BigOperators
attribute [local irreducible] Nat.clog UniversalMachine.programPrefix TeamTapeInput.digits VPVNP.BurstRAM.wordBits
set_option autoImplicit false
local_atom "hdr" => fun j : Fin (deliveries).entries =>
  W.seedUseHeader position ((bundleIdx j).2) (sourceSlot j) (boxStart j) copies
local_atom "stored" => fun j : Fin (deliveries).entries =>
  W.seedStored position code sites edges ports ch gp ((bundleIdx j).2)
local_atom "nativeFactors" => fun j : Fin (deliveries).entries =>
  W.nativeFactors position code sites edges ports ((bundleIdx j).2)

open RoutingISA.Transmission RoutingISA.LocalRow TeamContraction.JointHeader Routing VPVNP.BurstRAM CellAddressPhysical CellAddressCircuit
open BorderVNP.Cube
local_atom "task" => SignedTaskArena.Layout.mk arena (cube.cubeID e) parameters
local_atom "allRows" => calibrated G₀ lit order position W code sites edges ports table words good
local_atom "demandRows" => RoutingOutputs.NativeDemands.rows net cell edge port deliveries original live gap
local_atom "recv" => RoutingOutputs.NativeDemands.receiver net cell edge port deliveries original live gap (allRows).choose
local_atom "weight" => fun i : Fin (demandRows).length => (demandRows)[i.val].width
local notation3 (prettyPrint := false) "decl(" w ")" => Prod.mk
  (Fin.ofNat ((arena).n+1) (readCode ((arena).n+1) (w).1))
  (fun (a : Sym2 (Fin (arena).header.d)) (i : Fin ((arena).n+1)) =>
    readCode ((arena).header.cap+1) ((w).2 a i))
local_atom "reportEdgeEq" =>
  (atReport(signedReportArena_cables) plan p fit W position code sites edges ports table words good seeds free count
    pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits).symm
local notation3 (prettyPrint := false) "selected(" f ")" =>
  atReport(f) plan p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
      calibrated lit hd number parameters arenaBase profileBits

/-- The original selected capacity certificate discharges the capacity branch for
the common frame on all exteriors and all matching routed assignments. -/
theorem signedCandidateReportTest_capacity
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
    {extra exponent budgetExp dlog Q A B₀ depthIndex H reserve ceiling outCount field : ℕ}
    {scale : EpochScales S (cube.pred+1) extra}
    (sched : JointSchedule.{0} scale (exponent+1) dlog Q A B₀ depthIndex)
    (initial : TeamContraction.ProcessorSlots.StartupArena) (dirs : SignedTaskArena.GeometryDirectories)
    (length : r=stretch sched.ρ (k+1)) (chart : CoverScale.initialDepth (Cube D) r (k+1)=d+1)
    (history : T=epochs scale.τ (k+1)) (team : R=sched.physical.teamsPred (k+1))
    (sameParameters : parameters =
      (sched.frozenSignedTask cube (k+1) k s H initial deliveries reserve ceiling outCount field dirs).p)
    (hm : 0 < «m») (loads : plan.SewnCellLoads count link)
    (paid : FrozenIntervalBudget S (k+1) r d T copies header link mw budgetExp parameters)
    (dictionaryBound : ∀ t, num (pos t) ≤ parameters.report.gadgets-1)
    (inRange : declarationInRange raw)
    (geometryRep : ∀ z u, Packing.CellAddressPhysical.Represents net cell charges (B).siteID (B).edgeID (B).portID geom (input z u))
    (codes : ∀ c, (geom.cells c).val=c.val)
    (fieldWidths : ∀ c, guessedSize net cell c+siteSize net cell c charges+suppliedSize net cell c<2^polyWord)
    (wordFit : polyWord ≤ mw) (scanner : parameters.siteWidth ≤ mw ∧ parameters.siteWidth+parameters.bodyCap<2^mw)
    {query guesses gates : ℕ} (endFits : (task).endAddress mw query guesses gates<2^mw) :
    plan.signedCandidateReportTest (dictionary:=dictionary) (outputs:=outputs) p fit W position code sites edges
      ports table words good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase
      profileBits fixed raw site frame origin geom input .capacity := by
  intro z v
  exact ⟨SeedPlan.signedCandidateReportCapacity (D:=D) (m:=«m») (K:=K) (Gadget:=Gadget) (e:=e) (S:=S)
    (R:=R) (r:=r) (pins:=pins) (link:=link) (k:=k) (d:=d) (a:=a) (regs:=regs) (rw:=rw) (ec:=ec)
    (width:=width) (s:=s) (copies:=copies) (T:=T) (header:=header) (work:=work) (order:=order)
    (ns:=ns) (ne:=ne) (np:=np) (F:=F) (cells:=cells)
    (H:=H) (reserve:=reserve) (ceiling:=ceiling) (field:=field) (outputs:=outCount)
    plan p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits raw (site z) origin geom (input z) (fun _ _ _ => false)
    sched initial dirs length chart history team sameParameters hm loads paid dictionaryBound v inRange
    (geometryRep z) codes fieldWidths wordFit scanner endFits⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarSiteReportCapacity.lean
section

/-! # Capacity of the report processor reached by an admitted calendar site -/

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
  FieldProcessor.freeWidth Fintype.equivFin ChosenReader.charge stretch Branch.pairedTableParameters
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

variable (oper : FrozenExecutionAt cube b φ q adv c charge header (hm:=hm) (l+1)) (qpos : 1 ≤ Q)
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
local_atom "located₁" => cal.locatedGateTable oper.grid qpos position (initial₁)
local_atom "plan₁" => cal.seed.choose
local_atom "W₁" => cal.frozenWitness
local_atom "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local_atom "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local_atom "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local_atom "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local_atom "x₁" => fun _ : Unit => false

open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit

local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index

open JointHeader Routing RoutingISA.Evaluator.SignedPrep CellEntries
local_atom "planner₁" => cal.frozenPlannerTask oper.grid qpos position chart reader chargeFit

attribute [local irreducible] BooleanLayout.layout BooleanLayout.args publicWidth

/-- Space required on every typed site and common preparation frame at this frozen calendar. -/
noncomputable def SignedCalendarAt.SiteReportCapacityAt.{u} : Prop :=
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
    cal.frozenReportTest oper.grid qpos position chart reader chargeFit values hist
      (X:=X) (L:=wire) (broadcastHeader:=broadcastHeader) (pin:=pin) (pub:=pub) (mac:=mac)
      (reg:=reg) (mem:=mem) (pp:=pp) (lp:=lp) (representative:=representative) (group:=group)
      (initialBase:=initialBase) (receiving:=receiving) (pinSites:=pinSites) (inputFields:=inputFields)
      (broadcastFrame:=broadcastFrame) (guess:=guess) (I:=I) (resides:=resides) (keyID:=keyID) (sizes:=sizes)
      fixed raw.val site frame .capacity

/-- Before the frame is selected, the frozen report fits every admitted candidate
site and all its source cells on every routed assignment. -/
theorem SignedCalendarAt.frozenSiteReportCapacity.{u} :
    SignedCalendarAt.SiteReportCapacityAt.{u} cal oper qpos position chart reader chargeFit := by
  intro values hist X wire broadcastHeader pin pub mac reg mem pp lp representative group
    initialBase receiving pinSites inputFields broadcastFrame guess I instI resides keyID sizes fixed raw site frame
  let grid := oper.grid
  have funding := cal.frozenPrivateFunding oper.grid qpos position chart reader chargeFit oper.funding
  have loads : (plan₁).SewnCellLoads grid.count ℓ₁ := by
    rw [←grid.link_eq]
    exact oper.funding.1 Q (plan₁) grid.count
  have represented := cal.frozenReportGeometry_rep oper.grid qpos position chart reader chargeFit values hist
  have cellWords := cal.frozenSites_original_addressFit oper.grid qpos position chart reader chargeFit values hist
  have scanned := oper.scanner l size₁ initial₁ dir₁ cap₁ ceiling₁ (located₁).outputs w₁ (located₁).directories
  have endFits := (cal.frozenDeployedFeasiblePost oper.grid qpos position chart reader chargeFit oper.post).addresses.endFit
  have taskEq := (cal.frozenEarlyTask oper.grid qpos position chart reader chargeFit).symm.trans
    (cal.frozenPlannerTask_eq oper.grid qpos position chart reader chargeFit)
  rw [taskEq] at endFits
  unfold SignedCalendarAt.frozenReportTest SeedPlan.frozenCandidateReportTest
  apply SeedPlan.signedCandidateReportTest_capacity (sched:=b) (initial:=initial₁) (dirs:=(located₁).directories)
    (H:=header) (reserve:=cap₁) (ceiling:=ceiling₁) (outCount:=(located₁).outputs) (field:=w₁)
    (hm:=hm) (loads:=loads) (paid:=funding.1) (dictionaryBound:=funding.2.1)
    (endFits:=endFits) (geometryRep:=fun _ _ => represented.1) (codes:=represented.2)
    (fieldWidths:=cellWords) (wordFit:=le_rfl) (scanner:=scanned) (inRange:=raw.property)
    (length:=rfl) (chart:=grid.depth_eq.symm) (history:=rfl) (team:=rfl) (sameParameters:=rfl)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCandidateFragmentRoom.lean
section

/-! # The fragment directory of one returning candidate -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option quotPrecheck false
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock Routing
open BorderVNP.Cube Physical Tally TeamContraction JointHeader PackedHistoryCircuit
open FiniteEvaluator CellMacro.Generator DiagonalTallyAllocation DiagonalTallyCellReports
open Packing Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs GeometryAdvice
open DiagonalTallyPacketEmit

variable {R w budget s np bits lenBits cellBits dim : ℕ} {P σ : Type*} [Fintype P] [Fintype σ]
    {widths : P → ℕ} (task : SignedTaskArena.Layout) {D : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {raw : Broadcast task.cube.n task.cube.header.d task.cube.header.cap} {owner : ℕ → Fin (R+1)}
    {decl : LengthDeclaration task.cube.n task.cube.header.d} {group : Fin task.cube.header.d → Fin (R+1)}
    {frame receiving : ℕ} {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {pub ep : Arg → Word w} {mac em : TeamOpcode.Macros w 8} {reg bank : Bank w} {mem before : Memory w}
    {I : Type*} [Fintype I] {host : I → Fin task.cube.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {N : Network dim P widths} {cell : N.Site → Fin task.cube.cells} {A : Type*} {recv : A → Fin task.cube.cells} {amount : A → ℕ}
    (site : CandidateSite (R:=R) (X:=budget) task.cube D pp lp raw owner decl group frame receiving pins fields f guess pub mac reg mem
      host key sizes N cell recv amount)
    {prof gates words width tail gap bankBits : ℕ} {original : Fin D.entries → N.Site} {live : Fin (D.teams*D.sites) → P}
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin np)
    (F : Fields s task.cube.cables np task.cube.cells cellBits lenBits bits σ) {x : σ → Bool}
local_atom "first" => receiving+7*D.candidates
local_atom "origin" => Allocation.dest first prof gates words width
local_atom "tables" => bases origin task.cube.cables task.cube.cells D.entries
local_atom "ctl" => controlsBase origin task.cube.cables task.cube.cells D.entries (D.teams*D.sites)
local_atom "prior" => readings site.published.val.2.2
local_atom "written" => readings site.receipt.history.dataInput

/-- The arbitrary report returned on this candidate's owned memory yields its
complete issued directory, all 37 controls and the sparse receiving geometry. The only
run after the owned return used here is the control opener and report reader. -/
theorem CandidateSite.issuedFragmentRoom (u : Fin (R+1))
    (opened : Returns Evaluator.SignedPrep.controls ep em bank before)
    (reported : Returns prepareCellReports ep em opened.val.2.1 opened.val.2.2)
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {banks : CellBanks.Layout}
    {description : ℕ} (hdr : Fin D.entries → BottomReports.BundleHeader)
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fieldFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^bits)
    (allocation : ∀ c, suppliedSize N cell c+gap ≤ task.cube.cellStride)
    (image : Image F (siteID ∘ original) (portID ∘ live) x origin (readings site.geometry))
    (place : (privateLayout frame origin task.cube.cables task.cube.cells D.entries D.description gap).Image
      (readings site.geometry) D.entries (readings site.middle))
    (geomHeader : Header frame origin task.cube.cables task.cube.cells D.entries (readings site.geometry))
    {readerIn readerGuess readerGates : ℕ} (high : task.endAddress w readerIn readerGuess readerGates < 2^w)
    (reserve : task.cube.header.header=Allocation.stop first prof gates words width w)
    (complete : task.cube.cables*3+(RoutingOutputs.count task.cube.cables task.cube.cells D.entries (D.teams*D.sites)+
      ((task.cube.cells+(D.entries+task.cube.cells))+(37+tail))) ≤ words)
    {input : ℕ → ℕ} {home : Fin D.entries → Fin task.cube.cells} (native : NativeEntry task.cube frame ctl decl.1 R input prior written)
    (control : FrozenControlEntry task (task.openInputs u.val frame (tables).ends ctl (tables).livePairs
      (D.teams*D.sites) D.entries bankBits home hdr) frame (ep 0).val ctl (tables).ends w
      (fun c => suppliedSize N cell c) written (readings before))
    (seed : PreparedReportInput ep opened.val.2.2 cs q description)
    (alloc : ReportAllocation task.before task.after banks l cs q) (bankAt : banks.bankStart=task.cube.cellBank) :
    IssuedReportFrame task ep reported.val.2.2 (tables).ends ctl (D.directory pp lp).length := by
  have head : readings ep 0=frame := control.frame
  have low : frame+112≤receiving := site.origin ▸ site.placement.rawStart
  have rawAt : readings site.middle (frame+8)=receiving := site.origin ▸ site.placement.pointers.1
  have actual : readings (Directory.ISA.publish site.middle frame receiving (D.directory pp lp))=prior := by
    rw [site.actual,site.origin]
  have header := published_routing_header pp lp place geomHeader low (by unfold Allocation.dest Allocation.temp; omega)
  have ends := site.rows.choose_spec.choose
  rw [site.origin] at ends
  have keep : CubeAllocation.HostRetention task.cube frame prior written (readings before) :=
    ⟨control.retained.primary,fun j hj h₀ h₁ => (control.retained.lower j hj h₀ h₁).trans (native.low j hj),control.retained.tables⟩
  have one (j : ℕ) (small : j<112) (ne₁ : j≠13) (ne₂ : j≠46) : prior (frame+j)=readings before (frame+j) :=
    (keep.lower _ (by have := keep.primary; omega) (by omega) (by omega)).symm
  have room : ctl+37 ≤ task.cube.header.header := by
    rw [reserve]
    unfold RoutingOutputs.count at complete
    dsimp only [controlsBase,bases,Allocation.stop,Allocation.packed,Allocation.dense]
    omega
  have controlsAt (i : Fin 37) : written (ctl+i.val)=task.controls i.val :=
    (control.retained.lower _ (by have := i.isLt; omega) (by have := control.frameEnd; omega)
      (by have := control.frameEnd; omega)).symm.trans (control.controls i)
  have rest := task.signed_fragment_room ep u opened reported N cell aux siteID edgeID portID F D pp lp
    receiving prof gates words width tail (geom:=site.geometry) (placed:=site.middle) («written»:=written)
    (input:=input) (gap:=gap) (original:=original) (live:=live) (bankBits:=bankBits) (l:=l) (cs:=cs) (q:=q)
    («banks»:=banks) (description:=description) home hdr rep codes fieldFit
    (fun c => (Nat.le_add_right _ _).trans (allocation c)) image (head.symm ▸ place)
    high reserve complete (head.symm ▸ low) (head.symm ▸ rawAt) site.input.records controlsAt decl.1
  dsimp only at rest
  rw [head] at rest
  have ready := control.ready
  change OpenSuffix.Ready _ (readings ep 0) _ _ at ready
  rw [head] at ready
  rw [actual] at header rest
  have clean := rest header
    ((one 92 (by decide) (by decide) (by decide)).trans control.controlWord)
    ((one 72 (by decide) (by decide) (by decide)).trans control.placement.pointer)
    ends native keep ready control.placement seed alloc bankAt
  change ∃ fr : FragmentDirectoryInput ep reported.val.2.2, _
  simpa only [show (ep 0).val=frame from head] using clean

/-- The arbitrary report returned on this candidate's owned memory yields its
actual compact delivery count, sparse offsets and cell directory. The only
run after the owned return used here is the control opener and report reader. -/
theorem CandidateSite.fragmentRoom (u : Fin (R+1))
    (opened : Returns Evaluator.SignedPrep.controls ep em bank before)
    (reported : Returns prepareCellReports ep em opened.val.2.1 opened.val.2.2)
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {banks : CellBanks.Layout}
    {description : ℕ} (hdr : Fin D.entries → BottomReports.BundleHeader)
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fieldFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^bits)
    (allocation : ∀ c, suppliedSize N cell c+gap ≤ task.cube.cellStride)
    (image : Image F (siteID ∘ original) (portID ∘ live) x origin (readings site.geometry))
    (place : (privateLayout frame origin task.cube.cables task.cube.cells D.entries D.description gap).Image
      (readings site.geometry) D.entries (readings site.middle))
    (geomHeader : Header frame origin task.cube.cables task.cube.cells D.entries (readings site.geometry))
    {readerIn readerGuess readerGates : ℕ} (high : task.endAddress w readerIn readerGuess readerGates < 2^w)
    (reserve : task.cube.header.header=Allocation.stop first prof gates words width w)
    (complete : task.cube.cables*3+(RoutingOutputs.count task.cube.cables task.cube.cells D.entries (D.teams*D.sites)+
      ((task.cube.cells+(D.entries+task.cube.cells))+(37+tail))) ≤ words)
    {input : ℕ → ℕ} {home : Fin D.entries → Fin task.cube.cells} (native : NativeEntry task.cube frame ctl decl.1 R input prior written)
    (control : FrozenControlEntry task (task.openInputs u.val frame (tables).ends ctl (tables).livePairs
      (D.teams*D.sites) D.entries bankBits home hdr) frame (ep 0).val ctl (tables).ends w
      (fun c => suppliedSize N cell c) written (readings before))
    (seed : PreparedReportInput ep opened.val.2.2 cs q description)
    (alloc : ReportAllocation task.before task.after banks l cs q) (bankAt : banks.bankStart=task.cube.cellBank) :
    ∃ fr : FragmentDirectoryInput ep reported.val.2.2, fr.layout.count=(D.directory pp lp).length ∧
      task.fragments.cells=fr.layout.cells ∧ fr.layout.host.count=task.cube.cables ∧
      FragmentRows.SparseGeometry task fr.layout (tables).ends ctl := by
  obtain ⟨fr,_,count,_,cells,cables,_,_,geo⟩ := site.issuedFragmentRoom task aux siteID edgeID portID F u opened
    reported hdr rep codes fieldFit allocation image place geomHeader high reserve complete native control seed alloc bankAt
  exact ⟨fr,count,cells,cables,geo⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPublishedCandidateFragment.lean
section

/-! # The staged frozen source of a candidate fragment directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Physical MeanChoice GroupWeights LabelIndex Tally
open TeamContraction JointHeader LocalRow Transmission VPVNP.BurstRAM PackedHistoryCircuit
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open CellMacro.Generator
open scoped Classical

set_option maxRecDepth 6100
set_option maxHeartbeats 1200000

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout} {fields : (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {f : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {owner : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
    (site : ∀ u, CandidateSite (X:=X) t.cube d pp lp raw owner
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receiving (pins u) (fields u) (f u) (guess u) (pub u) (mac u) (reg u) (mem u)
      resides keyID sizes N cell recv size)
    (origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "base(" u ")" => (pub u 0).val
local notation3 (prettyPrint := false) "tables(" u ")" => bases (origin u) t.cube.cables t.cube.cells d.entries
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local_atom "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d ((Nat.succ_pos 1).trans_le (site 0).input.alphabet)
local_atom "owns" => greedyOwner R t.cube.b t.cube.s label recv size
variable {cb lb polyWord outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields ns t.cube.cables np t.cube.cells cb lb polyWord σ) {x : Fin (R+1) → σ → Bool}
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) (bank : Fin (R+1) → Fin d.entries → ℕ → Bool)
    {b gap : ℕ} (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))
local notation3 (prettyPrint := false) "report(" u ")" => reportLayout t.before t.after (base(u)) (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop

variable {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}

variable {N t cell recv size raw site origin state siteID edgeID portID F original live host hdr body factors bank slot}

/-- On one candidate, its staged publication and capacity give the physical
fragment directory produced by every returned control and report. The actual
issued gate table fixes all four geometric inputs. -/
theorem CandidateReportPublication.issuedFrameOnReturn
    (K : CandidateReportPublication N t cell recv size raw site origin siteID portID F original live
      (outputs:=outputs) (x:=x) (b:=b) (gap:=gap))
    (C : CandidateReportCapacity N t cell recv size raw site origin state siteID edgeID portID F
      host hdr body factors bank slot (x:=x) (gap:=gap))
    {q : NativeAssignments.Routed (blocks:=t.cube.header.blocks) (K:=t.cube.K) (h:=t.cube.h)
      (b:=t.cube.b) (s:=t.cube.s) owns}
    (opening : CandidateReportOpening N t cell recv size raw site origin state host hdr body factors slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) (b:=b) q)
    (u : Fin (R+1))
    (first : (site u).fresh=receiving+7*d.candidates)
    (located : origin u=GeometryAdvice.Allocation.dest (site u).fresh (site u).profile.length
      (site u).gates (site u).outputs (site u).width)
    (sized : TerminalCells.signedGridOutputCount t.cube.cables t.cube.cells d.entries (d.teams*d.sites) 37 0 ≤ (site u).outputs)
    (geomHeader : Header (base(u)) (origin u) t.cube.cables t.cube.cells d.entries (readings (site u).geometry))
    (advance : Returns controls (ep u) (em u) (er u) (out u))
    (report : Returns prepareCellReports (ep u) (em u) advance.val.2.1 advance.val.2.2)
    {L : ReportLayout} {cells : List (ReportCell L)} {cursor : ReportCursor} {banks : CellBanks.Layout} {description : ℕ}
    (seed : PreparedReportInput (ep u) advance.val.2.2 cells cursor description)
    (alloc : ReportAllocation t.before t.after banks L cells cursor) (baseBank : banks.bankStart=t.cube.cellBank) :
    ScheduleClock.IssuedReportFrame t (ep u) report.val.2.2 (tables(u)).ends (ctl(u)) (d.directory pp lp).length := by
  have input := (site u).input
  rw [K.literal u] at input
  have entry := (site u).receipt.native_entry t (site u).placement (f u) (K.old u) (origin u) t.cube.cables t.cube.cells
    K.pin K.subtotal (site u).fresh (site u).gates (site u).outputs (site u).width (site u).off (site u).ell
    (site u).control (site u).profile (site u).claims (site u).pad raw (site u).actual input
  have saved := opening.2 u
  have placed := K.place u
  have image := K.image u
  rw [(site u).origin] at geomHeader placed saved entry
  rw [K.address u] at entry
  rw [first] at located
  have reserve : t.cube.header.header=GeometryAdvice.Allocation.stop (receiving+7*d.candidates)
      (site u).profile.length (site u).gates (site u).outputs (site u).width w := by
    rw [←first]
    exact congrArg (fun h => h.header) (site u).input.geometry
  rw [located] at image placed saved entry geomHeader ⊢
  exact (site u).issuedFragmentRoom t (fun v => Site.size (state v)) siteID edgeID portID F u advance report
    (tail:=0) hdr (C.net u) C.codes C.widths C.allocation image placed geomHeader C.endFit reserve sized
    entry saved seed alloc baseBank

/-- The compacted roster and the physical cell and cable dimensions of the
candidate's returned sparse frame. -/
theorem CandidateReportPublication.fragmentOnReturn
    (K : CandidateReportPublication N t cell recv size raw site origin siteID portID F original live
      (outputs:=outputs) (x:=x) (b:=b) (gap:=gap))
    (C : CandidateReportCapacity N t cell recv size raw site origin state siteID edgeID portID F
      host hdr body factors bank slot (x:=x) (gap:=gap))
    {q : NativeAssignments.Routed (blocks:=t.cube.header.blocks) (K:=t.cube.K) (h:=t.cube.h)
      (b:=t.cube.b) (s:=t.cube.s) owns}
    (opening : CandidateReportOpening N t cell recv size raw site origin state host hdr body factors slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) (b:=b) q)
    (u : Fin (R+1))
    (first : (site u).fresh=receiving+7*d.candidates)
    (located : origin u=GeometryAdvice.Allocation.dest (site u).fresh (site u).profile.length
      (site u).gates (site u).outputs (site u).width)
    (sized : TerminalCells.signedGridOutputCount t.cube.cables t.cube.cells d.entries (d.teams*d.sites) 37 0 ≤ (site u).outputs)
    (geomHeader : Header (base(u)) (origin u) t.cube.cables t.cube.cells d.entries (readings (site u).geometry))
    (advance : Returns controls (ep u) (em u) (er u) (out u))
    (report : Returns prepareCellReports (ep u) (em u) advance.val.2.1 advance.val.2.2)
    {L : ReportLayout} {cells : List (ReportCell L)} {cursor : ReportCursor} {banks : CellBanks.Layout} {description : ℕ}
    (seed : PreparedReportInput (ep u) advance.val.2.2 cells cursor description)
    (alloc : ReportAllocation t.before t.after banks L cells cursor) (baseBank : banks.bankStart=t.cube.cellBank) :
    ∃ fr : ScheduleClock.FragmentDirectoryInput (ep u) report.val.2.2, fr.layout.count=(d.directory pp lp).length ∧
      t.fragments.cells=fr.layout.cells ∧ fr.layout.host.count=t.cube.cables ∧
      FragmentRows.SparseGeometry t fr.layout (tables(u)).ends (ctl(u)) := by
  obtain ⟨fr,_,count,_,cells,cables,_,_,geo⟩ :=
    K.issuedFrameOnReturn C opening u first located sized geomHeader advance report seed alloc baseBank
  exact ⟨fr,count,cells,cables,geo⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCandidatePublishedOwners.lean
section

/-! # The owner words on a single opened candidate publication -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Physical MeanChoice GroupWeights LabelIndex Tally
open TeamContraction JointHeader LocalRow Transmission VPVNP.BurstRAM PackedHistoryCircuit
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open CellMacro.Generator
open scoped Classical

set_option maxRecDepth 6100
set_option maxHeartbeats 1200000

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout} {fields : (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {f : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {owner : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
    (site : ∀ u, CandidateSite (X:=X) t.cube d pp lp raw owner
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receiving (pins u) (fields u) (f u) (guess u) (pub u) (mac u) (reg u) (mem u)
      resides keyID sizes N cell recv size)
    (origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "base(" u ")" => (pub u 0).val
local notation3 (prettyPrint := false) "tables(" u ")" => bases (origin u) t.cube.cables t.cube.cells d.entries
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local_atom "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d ((Nat.succ_pos 1).trans_le (site 0).input.alphabet)
local_atom "owns" => greedyOwner R t.cube.b t.cube.s label recv size
variable {cb lb polyWord outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields ns t.cube.cables np t.cube.cells cb lb polyWord σ) {x : Fin (R+1) → σ → Bool}
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) (bank : Fin (R+1) → Fin d.entries → ℕ → Bool)
    {b gap : ℕ} (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))
local notation3 (prettyPrint := false) "report(" u ")" => reportLayout t.before t.after (base(u)) (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop

variable {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}

variable {N t cell recv size raw site origin state siteID edgeID portID F original live host hdr body factors bank slot}

/-- The actual native owner of the chosen route is the owner retained by a returned report
and its subsequent stable sparse emission. -/
theorem CandidateReportPublication.proposedOwnersOnReturn
    (K : CandidateReportPublication N t cell recv size raw site origin siteID portID F original live
      (outputs:=outputs) (x:=x) (b:=b) (gap:=gap))
    {q : NativeAssignments.Routed (blocks:=t.cube.header.blocks) (K:=t.cube.K) (h:=t.cube.h)
      (b:=t.cube.b) (s:=t.cube.s) owns}
    (opening : CandidateReportOpening N t cell recv size raw site origin state host hdr body factors slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) (b:=b) q)
    (ownerAt : ∀ c : Fin t.cube.cells, routedOwnerWord t.cube owns label q c.val=(owner c.val).val)
    (u : Fin (R+1)) (advance : Returns controls (ep u) (em u) (er u) (out u))
    (report : Returns prepareCellReports (ep u) (em u) advance.val.2.1 advance.val.2.2)
    {L : ReportLayout} {cs : List (ReportCell L)} {cursor : ReportCursor} {banks : CellBanks.Layout}
    {description : ℕ} (seed : PreparedReportInput (ep u) advance.val.2.2 cs cursor description)
    (alloc : ReportAllocation t.before t.after banks L cs cursor) (bankAt : banks.bankStart=t.cube.cellBank)
    {fit : (FragmentRows.Layout.fromFrame (ep u 0).val (readings report.val.2.2)).Fits w (readings report.val.2.2)}
    {cc : t.fragments.cells=(FragmentRows.Layout.fromFrame (ep u 0).val (readings report.val.2.2)).cells}
    (emission : FragmentRows.SparseEmission t (FragmentRows.Layout.fromFrame (ep u 0).val
      (readings report.val.2.2)) report.val.2.2 fit cc) :
    ∀ c : Fin t.cube.cells,
      (t.controlRows u.val (ep u 0).val (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites)).owner
        (readings emission.output) c.val=(owns q.1 (label c (chosen t.cube.b t.cube.s q.1))).val := by
  have input := (site u).input
  rw [K.literal u] at input
  have native := (site u).receipt.native_entry t (site u).placement (f u) (K.old u) (origin u) t.cube.cables t.cube.cells
    K.pin K.subtotal (site u).fresh (site u).gates (site u).outputs (site u).width (site u).off (site u).ell
    (site u).control (site u).profile (site u).claims (site u).pad raw (site u).actual input
  have selected := fun c => (congrArg Fin.val ((site u).receipt.owners c)).trans (ownerAt c).symm
  have actual := (ReportsThrough.mk advance report).frozenNativeOwners t host hdr native
    (routedOwnerWord t.cube owns label q) selected (opening.2 u) (K.space u) seed alloc bankAt emission
  exact fun c => (actual.2 c).trans (routedOwnerWord_at t.cube owns label q c)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end
