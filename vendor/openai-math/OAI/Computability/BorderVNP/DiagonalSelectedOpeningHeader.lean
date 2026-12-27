-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.DiagonalSignedDemandPacket
import OAI.Computability.BorderVNP.DiagonalCalendarPairCapacity
import OAI.Computability.BorderVNP.DiagonalCalendarLookupHostWords
import OAI.Computability.BorderVNP.DiagonalSelectedReachedPacket
import OAI.Computability.BorderVNP.DiagonalCandidateOpenedMemory
import OAI.Computability.BorderVNP.DiagonalPositiveHeaderReturns
import OAI.Computability.BorderVNP.DiagonalCalendarMarkedAssignedReportFields
import OAI.Computability.BorderVNP.DiagonalCalendarMarkedReportEmission

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/PackedCableOrderCast.lean
section

/-! # Reindexing the padded sparse cable directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical

variable {D C ne ne' : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (he : ne=ne')

/-- Transporting the length of the ambient sparse cable table preserves
the order of the occupied crossing edges. -/
theorem cableOrder_cast :
    cableOrder N cell (edge.trans (finCongr he).toEmbedding) = cableOrder N cell edge := by
  subst ne'
  rfl

/-- On the transported table each live bit occupies its original directed
packet slot, including its ordinal within the cable. -/
theorem packedSlotEmbedding_cast_cables {n d : ℕ} (labels : Fin C → Label (n+1) d) (blocks bc : ℕ)
    (pack : ∀ u, load (cablePair (cableOrder N cell edge) (crossSrc N cell) (crossDst N cell) labels)
      (crossWidth N cell ∘ (cableOrder N cell edge).symm) u ≤ blocks*bc)
    (pack' : ∀ u, load (cablePair (cableOrder N cell (edge.trans (finCongr he).toEmbedding))
      (crossSrc N cell) (crossDst N cell) labels)
      (crossWidth N cell ∘ (cableOrder N cell (edge.trans (finCongr he).toEmbedding)).symm) u ≤ blocks*bc) :
    packedSlotEmbedding N cell (cableOrder N cell (edge.trans (finCongr he).toEmbedding)) labels blocks bc pack' =
      packedSlotEmbedding N cell (cableOrder N cell edge) labels blocks bc pack := by
  subst ne'
  rfl

variable [Fintype P] {np : ℕ} (port : P ↪ Fin np) (dir : Directory.Layout)
    (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)
    (bounds : dir.DestinationBounds)

/-- Every native destination key retains both its receiving cell and its
slab address under a transport of the padded cable count. -/
theorem destination_cast_cables :
    destination N cell (edge.trans (finCongr he).toEmbedding) port dir old live gap =
      destination N cell edge port dir old live gap := by
  subst ne'
  rfl

local notation3 (prettyPrint := false) "demand[" e "]" => rows N cell e port dir old live gap
local notation3 (prettyPrint := false) "labels[" e "," n "," d "," hd "]" =>
  meanPackedLabel N cell (receiver N cell e port dir old live gap bounds)
    (fun i : Fin (demand[e]).length => (demand[e])[i.val].width) (List.finRange C) n d hd

/-- The selected product labels use the genuine occupied demand widths and
receiver cells. Reindexing the padded cable interval fixes that entire choice. -/
theorem meanPackedLabel_cast_cables (n d : ℕ) (hd : 0<d) :
    labels[edge.trans (finCongr he).toEmbedding,n,d,hd] = labels[edge,n,d,hd] := by
  subst ne'
  rfl

local notation3 (prettyPrint := false) "ordered[" e "]" => cableOrder N cell e
local notation3 (prettyPrint := false) "bins[" e "," n "," d "," hd "]" =>
  cablePair (ordered[e]) (crossSrc N cell) (crossDst N cell) labels[e,n,d,hd]
local_atom "castEdge" => edge.trans (finCongr he).toEmbedding

/-- The true demand labels on the transported table have the original
capacity and send every occupied bit to the prescribed target slot. -/
theorem existsOpenedSlot_cast_cables (n d : ℕ) (hd : 0 < d) (blocks bc : ℕ)
    (target : LiveBit N cell ↪ Slot n d blocks bc)
    (pack : ∀ j, load bins[edge,n,d,hd] (crossWidth N cell ∘ (ordered[edge]).symm) j ≤ blocks*bc)
    (same : packedSlotEmbedding N cell (ordered[edge]) labels[edge,n,d,hd] blocks bc pack = target) :
    ∃ pack' : ∀ j, load bins[castEdge,n,d,hd] (crossWidth N cell ∘ (ordered[castEdge]).symm) j ≤ blocks*bc,
      packedSlotEmbedding N cell (ordered[castEdge]) labels[castEdge,n,d,hd] blocks bc pack' = target := by
  subst ne'
  exact ⟨pack,same⟩

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarFundedPairCapacity.lean
section

/-! # Crossing capacity on the cable table used by the funded report -/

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
local_atom "number₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local_atom "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local_atom "x₁" => fun _ : Unit => false

local_atom "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local_atom "selectedSites" => cal.frozenSites grid qpos position chart reader chargeFit
local_atom "P₁" => (signedProgram (cube.cubeID paid)).program
local_atom "free₁" => (selectedSites).enrichedFree prog₁ P₁ (l+1) ec₁ ℓ₁
local_atom "geoSeed" => ((plan₁).execute tape₁ order₁ position Unit).choose

open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyCellReports CellMacro.Generator
open Shortening.PublicCapacity Diagonal.CellEntries

local_atom "scalarIDs" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local_atom "ids" => (Fintype.equivFin (scalarIDs)).toEmbedding.trans Fin.valEmbedding
local_atom "labelIDs" => (ParseTable.numberedLabelEquiv ord l size₁).toEmbedding.trans Fin.valEmbedding
local_atom "bounds" => cal.frozenSpliceBounds grid
local_atom "seeds" => fun t i z => ((ExternalSew.RowTrace.seedNumber S (d₁+1) t i) z).val
local_atom "words" => (geoSeed).eval x₁
local_atom "matrices" => (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F
local notation3 (prettyPrint := false) "leafAt(" vs ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ vs x₁
local notation3 (prettyPrint := false) "histAt(" vs ")" => (packHistory (leafAt(vs)) (plan₁).compiled.machine.epoch T₁).Index
local notation3 (prettyPrint := false) "coreAt(" vs "," h ")" =>
  (plan₁).signedCoreDirectory prog₁ (geo₁).fits W₁ position labelIDs sites₁ edges₁ ports₁ vs
    words (leafAt(vs)).property seeds free₁ grid.count (Sum.inl : paid.Entry → scalarIDs) ids
    (bounds).2.1 h cube scales.α ξ₁ (bounds).1 (geo₁).literalSize (bounds).2.2 number₁ (selectedTask).p.privateGap
local notation3 (prettyPrint := false) "netAt(" vs "," h ")" =>
  EnrichedTape.network (pins := pins₁) prog₁ (geo₁).fits position free₁ grid.count
    (plan₁).compiled.machine (leafAt(vs)) rfl h
local notation3 (prettyPrint := false) "packetAt(" vs "," h ")" =>
  (plan₁).signedPackets grid.count tape₁ order₁ position W₁ labelIDs sites₁ edges₁ ports₁ vs
    words (leafAt(vs)).property cube scales.α ξ₁ (bounds).1 (geo₁).literalSize
    (bounds).2.2 (bounds).2.1 number₁ (selectedTask).p.privateGap h

open BorderVNP.Cube BorderVNP.Cube.Physical RoutingOutputs RoutingOutputs.NativeDemands

private theorem castCableCapacity {D C ne ne' n d : ℕ} {P : Type} {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne)
    (same : ne=ne') (labels : Fin C → Label (n+1) d) {bound placed : ℕ}
    (room : bound=placed)
    (capacity : ∀ pair, load (cablePair (cableOrder N cell edge) (crossSrc N cell) (crossDst N cell) labels)
      (crossWidth N cell ∘ (cableOrder N cell edge).symm) pair ≤ bound) :
    let order := cableOrder N cell (edge.trans (finCongr same).toEmbedding)
    ∀ pair, load (cablePair order (crossSrc N cell) (crossDst N cell) labels)
      (crossWidth N cell ∘ order.symm) pair ≤ placed := by
  dsimp only
  rw [cableOrder_cast N cell edge same]
  exact fun pair => (capacity pair).trans_eq room

local_atom "planner₁" => cal.frozenPlannerTask grid qpos position chart reader chargeFit

set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
/-- The cell labels in the packet selected by this very history. -/
noncomputable abbrev SignedCalendarAt.frozenFundedPacketLabel (values : matrices) (hist : histAt(values)) :=
  (packetAt(values,hist)).label

set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
/-- At every ordered pair of labels in the original packet, the cables addressed
by the funded emitter fit the block capacity of the planner. -/
theorem SignedCalendarAt.frozenFundedPairCapacity (values : matrices) (hist : histAt(values)) :
    let N := netAt(values,hist)
    let B := coreAt(values,hist)
    let labels := cal.frozenFundedPacketLabel grid qpos position chart reader chargeFit values hist
    let same := cal.frozenFundedCableCount grid qpos position chart reader chargeFit values hist
    let order := cableOrder N B.cell (B.edgeID.trans (finCongr same).toEmbedding)
    ∀ pair, load (cablePair order (crossSrc N B.cell) (crossDst N B.cell) labels)
      (crossWidth N B.cell ∘ order.symm) pair ≤
      (planner₁).cube.header.blocks*((planner₁).cube.h*(planner₁).cube.b) := by
  let layout := cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit
  let room := congrArg (fun t : SignedTaskArena.Layout => t.cube.header.blocks*(t.cube.h*t.cube.b)) layout
  exact castCableCapacity (netAt(values,hist)) (coreAt(values,hist)).cell (coreAt(values,hist)).edgeID
    (cal.frozenFundedCableCount grid qpos position chart reader chargeFit values hist) (packetAt(values,hist)).label
    room (cal.frozenSites_pairCapacity grid qpos position chart reader chargeFit values hist)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedReportPacking.lean
section

/-! # The original signed history fits in its rounded physical cable blocks -/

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
variable (arenaBase profileBits : ℕ)
local_atom "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
open Packing.CellAddressCircuit Packing.CellAddressPhysical RoutingOutputs Packing.Directory

local_atom "allRows" => calibrated G₀ lit order position W code sites edges ports table words good
local_atom "nativeRows" => NativeDemands.rows net cell edge port deliveries original live gap
local_atom "receiver" => NativeDemands.receiver net cell edge port deliveries original live gap (allRows).choose
local_atom "weights" => fun j : Fin (nativeRows).length => (nativeRows)[j.val].width
local_atom "publicCodes" =>
  meanPackedLabel net cell receiver weights (List.finRange cells) cube.pred (BorderVNP.Cube.alphabet α (k+1)) hd

/-- The cell labels printed for the original history, using the widths
and receivers of its own delivered records. -/
noncomputable def issuedReportLabels : Fin cells → BorderVNP.Cube.Label (cube.pred+1) (BorderVNP.Cube.alphabet α (k+1)) :=
  publicCodes

local_atom "labels" => plan.issuedReportLabels p fit W position code sites edges ports
  table words good free count hp q cube α ξ calibrated lit hd number parameters

/-- For each directed pair of chosen cell labels, the actual crossing widths
in sparse cable order fit in the allocated report blocks at this history. -/
theorem issuedReportPacking (j : BorderVNP.Cube.Label (cube.pred+1) (BorderVNP.Cube.alphabet α (k+1)) ×
    BorderVNP.Cube.Label (cube.pred+1) (BorderVNP.Cube.alphabet α (k+1))) :
    load (cablePair (NativeDemands.cableOrder net cell edge) (crossSrc net cell) (crossDst net cell) labels)
      (crossWidth net cell ∘ (NativeDemands.cableOrder net cell edge).symm) j ≤ (arena).header.blocks*(cube.h*cube.b) := by
  let capacity := (allRows).choose_spec q number edge port gap
  exact load_le_blocks (NativeDemands.cableOrder net cell edge) (crossSrc net cell) (crossDst net cell)
    (crossWidth net cell) publicCodes (fun e => e.property) ((Nat.cast_nonneg _).trans capacity.dataVolume)
    cube.block_pos (pow_pos hd _) (meanPackedLoads net cell receiver weights (List.finRange cells)
      (List.nodup_finRange cells) (by ext; simp) cube.pred (BorderVNP.Cube.alphabet α (k+1)) hd capacity).1 j

local_atom "issuedB" => plan.signedCoreDirectory p fit W position code sites edges ports table
  words good seeds free count pos num hp q cube α ξ calibrated lit hd number gap
local_atom "cableCensus" =>
  (plan.signedReportArena_cables p fit W position code sites edges ports table words good seeds free count
    pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits).symm

/-- The physical opening of the selected sparse cable table uses the issued
slot of each crossing bit. Its owner labels are computed on the hardware's
own transported row and receiver tables. -/
theorem issuedOpeningSlots :
    let hardware := (issuedB).edgeID.trans (finCongr cableCensus).toEmbedding
    let rows := NativeDemands.rows net (issuedB).cell hardware (issuedB).portID deliveries original live gap
    let recv := NativeDemands.receiver net (issuedB).cell hardware (issuedB).portID deliveries original live gap
      (allRows).choose
    let label := meanPackedLabel net (issuedB).cell recv (fun i : Fin rows.length => rows[i.val].width)
      (List.finRange cells) cube.pred (BorderVNP.Cube.alphabet α (k+1)) hd
    let ord := NativeDemands.cableOrder net (issuedB).cell hardware
    ∃ pack : ∀ g, load (cablePair ord (crossSrc net (issuedB).cell) (crossDst net (issuedB).cell) label)
        (crossWidth net (issuedB).cell ∘ ord.symm) g ≤ (arena).header.blocks*(cube.h*cube.b),
      packedSlotEmbedding net (issuedB).cell ord label (arena).header.blocks (cube.h*cube.b) pack = (issuedB).slot := by
  let pack := plan.issuedReportPacking p fit W position code sites edges ports table words good free count hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits
  exact NativeDemands.existsOpenedSlot_cast_cables net cell edge cableCensus port deliveries original live gap
    (allRows).choose cube.pred (BorderVNP.Cube.alphabet α (k+1)) hd (arena).header.blocks (cube.h*cube.b)
    (issuedB).slot pack (plan.issuedReportSlot p fit W position code sites edges ports table words good seeds free count
      pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits pack)

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedOpeningHeader.lean
section

/-! # The emitted original header in the selected native cable coordinates -/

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
/-- The six fields read by the native owner test use the original report's
absolute private slot and site base, even in the resized cable directory. -/
theorem issuedOpeningHeader {hardwareCables : ℕ} (he : (B).edgeRows=hardwareCables) (j : Fin (deliveries).entries) :
    (W.frozenBundleShapes position ((fan S)^T) copies j).header
      ((arena).cellBank+(cell (original j)).val*(arena).cellStride+
        (RoutingOutputs.NativeDemands.destination net cell ((B).edgeID.trans (finCongr he).toEmbedding)
          (B).portID deliveries original live gap (.inl j)).2)
      (siteBase net cell (cell (original j)) (B).siteID charges ⟨original j,rfl⟩) = hdr j := by
  have dest := congrArg (fun f => (f (.inl j)).2)
    (RoutingOutputs.NativeDemands.destination_cast_cables net cell (B).edgeID he
      (B).portID deliveries original live gap)
  rw [dest]
  rfl

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end
