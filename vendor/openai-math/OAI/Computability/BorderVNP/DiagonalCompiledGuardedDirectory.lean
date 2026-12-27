-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Computability.BorderVNP.DiagonalIssuedProfileHeader
import OAI.Computability.BorderVNP.DiagonalSignedDemandPacket
import OAI.Computability.BorderVNP.DiagonalPhysicalMeanOwner
import OAI.Computability.BorderVNP.DiagonalFrozenReportSiteRoom

-- OAI/Computability/BorderVNP/DiagonalNativeDemandCore.lean
section

/-! # Private coordinates selected by the same directory as the signed packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing Diagonal Diagonal.CellEntries BorderVNP.Cube Cube.Physical NativeAssignments Packing.Inherited
open scoped Classical

variable {D C sv ne np r : ℕ} {P K : Type} [Fintype P] [Field K] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (site : N.Site ↪ Fin sv)
    (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np) (state : Site.Programs N)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site)
    (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (gap : ℕ) (bounds : dir.DestinationBounds) (cube : FixedCube K)
    {d : ℕ} (hd : 0<d) {volume : ℝ} {cap : ℕ}

local notation "list" => rows N cell edge port dir old live gap
local notation "recv" => receiver N cell edge port dir old live gap bounds
local notation3 (prettyPrint := false) "cost" => fun i : Fin (list).length => (list)[i.val].width

/-- All private call indices on the native packet. The prefix scan of the
actual delivery rows determines both the padded slots and greedy owners. -/
noncomputable def checkedDirectory
    (budget : PackedLabelBudget N cell recv cost volume cap (d^(cube.pred+1))) :
    CoreDirectory N cube.pred d (blocksFor volume (cube.h*cube.b) (d^(cube.pred+1))) cube.b cube.h cube.copies r where
  cells := C
  siteRows := sv
  edgeRows := ne
  portRows := np
  cell := cell
  siteID := site
  edgeID := edge
  portID := port
  programs := state
  owners := greedyOwner r cube.b cube.width (meanPackedLabel N cell recv cost (List.finRange C) cube.pred d hd) recv cost
  slot := meanPackedEmbedding N cell recv cost (cableOrder N cell edge) (List.finRange C)
    (List.nodup_finRange C) (by ext; simp) cube.pred d hd cube.block_pos budget

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CubePhysicalNumberedReadback.lean
section

/-! # Recovering a numbered packet subtotal from the routed path and its owners -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.PacketPlacement

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical
open scoped Classical

variable {D n d b h K s B T H U : ℕ} {P Team Param Gadget : Type}
    {bits : P → ℕ} {N : Network D P bits} [Fintype Team] [Fintype Param]

/-- Reading the same path and the same team for each group suffices to
recover every entry of the numbered, current-owner subtotal. -/
theorem read_nativeRow (packet : PacketPlacement Team n d b h K N) (t : Tracked Team Param Gadget B N)
    (x : Ports bits) (pos : TableEntry n b h K s → Gadget) (u : packet.Passing t x pos)
    (team : Team ≃ Fin T) (param : Param ≃ Fin H) (scalar : Gadget ≃ Fin U)
    (a : Path N packet.cell n d packet.blocks b h K s) (owners : Fin d → Fin T)
    (path : u.val = a) (assigned : team ∘ packet.team a.2.2.2.1 = owners) :
    physicalRow packet.slot (numberTables param scalar t.tags) x (fun _ => scalar ∘ pos)
      (t.words.number team param scalar) packet.label owners a = packet.nativeRow t x pos u team param scalar := by
  rw [nativeRow, path, assigned]

end Diagonal.CellEntries.PacketPlacement


namespace Cube.Physical.NativeAssignments.CoreDirectory

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs Diagonal.CellEntries
open scoped Classical

variable {D n d blocks b h K s r w H U : ℕ} {P J Team Param Gadget Hidden : Type}
    [Fintype P] [Fintype Team] [Fintype Param] {bits : P → ℕ} {N : Network D P bits}

/-- Counts computed from the independent work bits and cube path in the
receiver's original routed input, with the team assignment of that input. -/
noncomputable def recoveredRow (B : CoreDirectory N n d blocks b h K r)
    (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (widths : ∀ j, (B.programs (host j)).birth.work = mult j*(slabs j).stride)
    (hidden : BottomChoices slabs mult ≃ Hidden) (source : Hidden → Tracked Team Param Gadget w N)
    (x : Ports bits) (pos : TableEntry n b h K s → Gadget) (label : Fin B.cells → Label (n+1) d)
    (team : Team ≃ Fin (r+1)) (param : Param ≃ Fin H) (scalar : Gadget ≃ Fin U)
    (v : B.Route s × B.Bank) : Fin (r+1) → Fin (H+U) → ℕ :=
  let z := hidden (extractBottom N B.cell B.siteID (placedSize N B.programs) B.owners slabs mult
    (fun _ j => retainedLocation N B.programs host slabs mult widths j) v.1.val v.2)
  let path := rawPath N B.cell B.edgeID B.programs B.owners v.1.val v.2
  physicalRow B.slot (numberTables param scalar (source z).tags) x (fun _ => scalar ∘ pos)
    ((source z).words.number team param scalar) label (B.owners v.1.val.1) path

/-- The two coordinates recovered by the guard determine both the scalar
and the parameter subtotal of each individual receiver. -/
theorem recoveredRow_of_read (B : CoreDirectory N n d blocks b h K r)
    (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (widths : ∀ j, (B.programs (host j)).birth.work = mult j*(slabs j).stride)
    (hidden : BottomChoices slabs mult ≃ Hidden) (source : Hidden → Tracked Team Param Gadget w N)
    (x : Ports bits) (pos : TableEntry n b h K s → Gadget) (label : Fin B.cells → Label (n+1) d)
    (team : Team ≃ Fin (r+1)) (param : Param ≃ Fin H) (scalar : Gadget ≃ Fin U)
    (v : B.Route s × B.Bank)
    (z : Hidden) (a : Path N B.cell n d blocks b h K s)
    (read : B.Reads host slabs mult widths hidden v z a) :
    B.recoveredRow host slabs mult widths hidden source x pos label team param scalar v =
    physicalRow B.slot (numberTables param scalar (source z).tags) x (fun _ => scalar ∘ pos)
      ((source z).words.number team param scalar) label (B.owners a.2.2.2.1) a := by
  obtain ⟨hz, ha⟩ := read
  subst z a
  rfl

/-- The packet placement in original batch indices represented by a
native directory with this scalar-label table and team numbering. -/
noncomputable def packetView (B : CoreDirectory N n d blocks b h K r) (label : Fin B.cells → Label (n+1) d)
    (team : Team ≃ Fin (r+1)) : PacketPlacement Team n d b h K N where
  Cell := Fin B.cells
  cell := B.cell
  blocks := blocks
  slot := B.slot
  label := label
  team := fun sel g => team.symm (B.owners sel g)

/-- Transport a returned private read to the original packet's row. Taking
the equality of placements first keeps all dependent path coordinates on
the same cell set and occupied-slot embedding. -/
theorem recoveredRow_on_packet (B : CoreDirectory N n d blocks b h K r)
    (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (widths : ∀ j, (B.programs (host j)).birth.work = mult j*(slabs j).stride)
    (hidden : BottomChoices slabs mult ≃ Hidden) (source : Hidden → Tracked Team Param Gadget w N)
    (x : Ports bits) (pos : TableEntry n b h K s → Gadget) (label : Fin B.cells → Label (n+1) d)
    (team : Team ≃ Fin (r+1)) (param : Param ≃ Fin H) (scalar : Gadget ≃ Fin U)
    (v : B.Route s × B.Bank) (packet : PacketPlacement Team n d b h K N) (same : packet = B.packetView label team)
    (z : Hidden) (u : packet.Passing (source z) x pos)
    (presentation : B.Passing (source z).tags x pos = packet.Passing (source z) x pos)
    (read : B.Reads host slabs mult widths hidden v z ((Equiv.cast presentation).symm u).val) :
    B.recoveredRow host slabs mult widths hidden source x pos label team param scalar v =
      packet.nativeRow (source z) x pos u team param scalar := by
  subst packet
  let a := ((Equiv.cast presentation).symm u).val
  refine (B.recoveredRow_of_read host slabs mult widths hidden source x pos label team param scalar v z a read).trans ?_
  refine (B.packetView label team).read_nativeRow (source z) x pos u team param scalar a (B.owners a.2.2.2.1) rfl ?_
  exact funext fun g => team.apply_symm_apply _

end Cube.Physical.NativeAssignments.CoreDirectory

namespace Packing.RoutingOutputs.NativeDemands

open Crossing Diagonal Diagonal.CellEntries BorderVNP.Cube Cube.Physical NativeAssignments Packing.Inherited
open scoped Classical

variable {D C sv ne np r : ℕ} {P K : Type} [Fintype P] [Field K] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (site : N.Site ↪ Fin sv)
    (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np) (state : Site.Programs N)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site)
    (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (gap : ℕ) (bounds : dir.DestinationBounds) (cube : FixedCube K)
    {d : ℕ} (hd : 0<d) {volume : ℝ} {cap : ℕ}

local notation "list" => rows N cell edge port dir old live gap
local notation "recv" => receiver N cell edge port dir old live gap bounds
local notation3 (prettyPrint := false) "cost" => fun i : Fin (list).length => (list)[i.val].width

/-- The layout used by the original tagged expansion is exactly the native
directory's occupied slots, scan labels, and transported greedy teams. -/
theorem packet_eq_directoryView {Team : Type}
    (budget : PackedLabelBudget N cell recv cost volume cap (d^(cube.pred+1)))
    (team : Team ≃ Fin (r+1)) :
    let placed := packet N cell edge port dir old live gap bounds cube team.symm hd budget
    placed = (checkedDirectory (r:=r) N cell site edge port state dir old live gap bounds cube hd budget).packetView
      placed.label team := rfl

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedPacketOwner.lean
section

/-! # Native report ownership for the selected packet and its original sparse directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing Diagonal Diagonal.CellEntries BorderVNP.Cube Cube.Physical NativeAssignments Packing.Inherited
open scoped Classical

variable {D C sv ne np r : ℕ} {P K : Type} [Fintype P] [Field K] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (site : N.Site ↪ Fin sv)
    (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np) (state : Site.Programs N)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site)
    (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (gap : ℕ) (bounds : dir.DestinationBounds) (cube : FixedCube K)
    {d : ℕ} (hd : 0<d) {volume : ℝ} {cap : ℕ}

local notation "list" => rows N cell edge port dir old live gap
local notation "recv" => receiver N cell edge port dir old live gap bounds
local notation3 (prettyPrint := false) "cost" => fun i : Fin (list).length => (list)[i.val].width

/-- The directory and packet use the same delivery ordinal and the same
conditional-mean labels. The packet labels can therefore be used directly
with a declaration read back at one candidate's entry. -/
theorem checkedDirectory_packetOwners {Team : Type} (teams : Fin (r+1) ≃ Team)
    (budget : PackedLabelBudget N cell recv cost volume cap (d^(cube.pred+1))) :
    let selected := checkedDirectory (r:=r) N cell site edge port state dir old live gap bounds cube hd budget
    let labels := (packet N cell edge port dir old live gap bounds cube teams hd budget).label
    selected.owners=(greedyOwner r cube.b cube.width labels recv cost) := rfl

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalNativeReportSlot.lean
section

/-! # The native cube report uses the selected history's directed crossing slots -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing Diagonal Diagonal.CellEntries BorderVNP.Cube Cube.Physical NativeAssignments Packing.Inherited
open scoped Classical

variable {D C sv ne np r : ℕ} {P K : Type} [Fintype P] [Field K] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (site : N.Site ↪ Fin sv)
    (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np) (state : Site.Programs N)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site)
    (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (gap : ℕ) (bounds : dir.DestinationBounds) (cube : FixedCube K)
    {d : ℕ} (hd : 0<d) {volume : ℝ} {cap : ℕ}

local notation "list" => rows N cell edge port dir old live gap
local notation "recv" => receiver N cell edge port dir old live gap bounds
local notation3 (prettyPrint := false) "cost" => fun i : Fin (list).length => (list)[i.val].width

/-- A physical host table can prove the cable capacity independently. The resulting
within-bin addresses are exactly the bits used by the native signed packet. -/
theorem checkedDirectory_host_slot (budget : PackedLabelBudget N cell recv cost volume cap (d^(cube.pred+1)))
    (size : ∀ j, load (cablePair (cableOrder N cell edge) (crossSrc N cell) (crossDst N cell)
      (meanPackedLabel N cell recv cost (List.finRange C) cube.pred d hd))
      (crossWidth N cell ∘ (cableOrder N cell edge).symm) j ≤
        blocksFor volume (cube.h*cube.b) (d^(cube.pred+1))*(cube.h*cube.b)) :
    packedSlotEmbedding N cell (cableOrder N cell edge)
      (meanPackedLabel N cell recv cost (List.finRange C) cube.pred d hd)
      (blocksFor volume (cube.h*cube.b) (d^(cube.pred+1))) (cube.h*cube.b) size =
    (checkedDirectory (r:=r) N cell site edge port state dir old live gap bounds cube hd budget).slot := by
  unfold checkedDirectory meanPackedEmbedding balancedPackedEmbedding
  rfl

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCompiledGuardedDirectory.lean
section

/-! # The concrete cell directory of the selected signed evaluator

The public seed plan fixes the original rows, the compiler, the physical
program and the packet. A pin fills the already placed free words. A
complete guarded choice then reconstructs its original verifier witnesses
and one passing path of that very packet. -/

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
local notation3 (prettyPrint := false) "axes" => Fintype.card (Cube D)
local notation3 (prettyPrint := false) "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local notation3 (prettyPrint := false) "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
local notation3 (prettyPrint := false) "C" => plan.compiled
local notation3 (prettyPrint := false) "mass" => initialMass (D:=D) (k+1) r d copies header
local notation3 (prettyPrint := false) "budget" => boundaryBudget S mass
local notation3 (prettyPrint := false) "word₀" => 60*logWidth r (k+1)
local notation3 (prettyPrint := false) "seedBlock" => GridHosts.inputBlockWidth r (k+1) axes d
local notation3 (prettyPrint := false) "seedCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation3 (prettyPrint := false) "desc" => seedDescriptionWidth (k+1) r axes d (header*logWidth r (k+1)) (BottomGridBank.bodyBudget seedCap)

variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation3 (prettyPrint := false) "baseProg" => Boundary.wiredSeedStatePrograms S W position code sites edges ports copies table words
local notation3 (prettyPrint := false) "source" => EnrichedTape.base (Gadget := Gadget) p fit W position leaf rfl
local notation3 (prettyPrint := false) "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "M" => (C).machine
local notation3 (prettyPrint := false) "rows" => (C).privateSiteRows key seeds
local notation3 (prettyPrint := false) "oldPorts" => privatePorts S key
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
local notation3 (prettyPrint := false) "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local notation3 (prettyPrint := false) "net" => EnrichedTape.network (pins := pins) p fit position free count M leaf rfl q
local notation3 (prettyPrint := false) "host" => ((Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2))).symm.toEmbedding.trans
  (enrichedOuterHosts M leaf q).site)
local notation3 (prettyPrint := false) "lastProgs" => (C).machine.terminalPrivatePrograms rows (num ∘ pos) leaf baseProg q
local notation3 (prettyPrint := false) "programs" => enrichedSewnPrograms G₁ axes d order position count M leaf rfl (Flat.portRows T (oldPorts T))
  hp q lastProgs
local notation3 (prettyPrint := false) "slabs" => fun j : Fin ((fan S)^T) × (Fin axes → Deck (d+2)) => W.seedSlab position code sites edges ports j.2
local notation3 (prettyPrint := false) "hidden" => W.bottomChoicesEquiv position edges slabs (fun _ => rfl)

open BorderVNP.Cube (TableEntry)
open BorderVNP.Cube.Physical Packing.CellAddresses Packing.BottomReports
open BorderVNP.Packing.RoutingOutputs.NativeDemands

variable {F : Type} [Field F] (cube : FixedCube F) (α ξ : ℝ)
    (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells) (gap : ℕ)

local notation3 (prettyPrint := false) "deliveries" => freeDirectory R r ((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))
  link tiles seedBlock ((fan S)^T*tiles) desc
local notation3 (prettyPrint := false) "cell" => fun v : (net).Site => number (reduceMove (depth S (d+1) T) ((lastState).route.origin v))
local notation3 (prettyPrint := false) "edge" => FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp (lastState).rows.edge
local notation3 (prettyPrint := false) "port" => (finProdFinEquiv.toEmbedding : FreeBlock R tiles ↪ Fin ((R+1)*tiles))
local notation3 (prettyPrint := false) "original" => originalDescriptionRows M leaf q deliveries rfl order
local notation3 (prettyPrint := false) "live" => (Equiv.refl (FreeBlock R tiles)).toEmbedding
local notation3 (prettyPrint := false) "packed" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap q
local notation3 (prettyPrint := false) "allRows" => calibrated G₀ lit order position W code sites edges ports table words good
local notation3 (prettyPrint := false) "rowBudget" => (allRows).choose_spec q number edge port gap
local notation3 (prettyPrint := false) "demandRows" => RoutingOutputs.NativeDemands.rows net cell edge port deliveries original live gap
local notation3 (prettyPrint := false) "recv" => RoutingOutputs.NativeDemands.receiver net cell edge port deliveries original live gap (allRows).choose
local notation3 (prettyPrint := false) "weight" => fun z : Fin (demandRows).length => (demandRows)[z.val].width

/-- The selected machine's true named terminal cells, padded cube routing,
originally inherited work programs, and wire and free-port address spaces. -/
noncomputable def signedCoreDirectory :
    CoreDirectory net cube.pred (BorderVNP.Cube.alphabet α (k+1)) (packed).blocks cube.b cube.h cube.copies R :=
  checkedDirectory net cell (lastState).rows.site edge port programs deliveries original live gap (allRows).choose cube hd rowBudget

local notation3 (prettyPrint := false) "B" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "terms" => EnrichedTape.tags p fit W position free count M leaf rfl y hy pos hp.block q
local notation3 (prettyPrint := false) "guards" => signedSewn_wellFormed W position code sites edges ports table C words good seeds key
  (num ∘ pos) G₁ count hp rfl q

/-- Each originally retained or newly created program on this physical
history satisfies the signed private cell checks. -/
theorem signedCore_wellFormed (v : (net).Site) :
    let L := (B).programs v
    L.birth.Local ∧ L.program.Schema ∧ L.program.RelativeBoxes ∧ L.program.SignFree := guards v


/-- The directory's occupied pad bits are exactly the crossing slots of the
packet in the numbered expansion. -/
theorem signedCore_slot : (B).slot = (packed).slot := rfl

/-- The native greedy group owner is the corresponding original-team ordinal
of the selected packet. -/
theorem signedCore_team (sel : BorderVNP.Cube.Packet cube.pred (BorderVNP.Cube.alphabet α (k+1)) (packed).blocks →
      BorderVNP.Cube.Selector cube.pred cube.copies cube.h) (g : Fin (BorderVNP.Cube.alphabet α (k+1))) :
    SewnTape.teamNumber (fan S) T copies R count ((packed).team sel g) = (B).owners sel g :=
  (SewnTape.teamNumber (fan S) T copies R count).apply_symm_apply _

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end
