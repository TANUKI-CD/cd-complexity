-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalRegisteredOwnerCoordinates
import OAI.Computability.BorderVNP.CubeRouteScheduledGuard
import OAI.Computability.BorderVNP.PackedNativeDemandRows
import OAI.Computability.BorderVNP.PackedSparseArgumentControls
import OAI.Computability.BorderVNP.DiagonalSignedPublicationPins
import OAI.Computability.BorderVNP.PackedTerminalHistoryFields
import OAI.Computability.BorderVNP.CubeRouteCalibratedTable
import OAI.Computability.BorderVNP.PackedHistoryRoutingControls
import OAI.Computability.BorderVNP.DiagonalHostReportRectangles
import OAI.Computability.BorderVNP.DiagonalSignedDemandPacket
import OAI.Computability.BorderVNP.FragmentDirectoryReturn
import OAI.Computability.BorderVNP.PackedBottomSelectedReports
import OAI.Computability.BorderVNP.PackedHistoryNormalizedRAM
import OAI.Computability.BorderVNP.PackedHistoryChosenProjectedReserved
import OAI.Computability.BorderVNP.PackedBankPacket
import OAI.Computability.BorderVNP.PackedReportPrivateWords
import OAI.Computability.BorderVNP.DiagonalTallyAllocatedInputsBundle
import OAI.Computability.BorderVNP.RoutingISASignedPrepReportDirectory
import OAI.Computability.BorderVNP.DiagonalReturnedClaimClock

-- OAI/Computability/BorderVNP/DiagonalSignedSlottedNetwork.lean
section

/-! # The signed writer at a returned network geometry and private placement -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank
open scoped Classical BigOperators

private theorem placedSize {A : Type*} [Fintype A] {C E : ℕ}
    (sc : A → Fin C) (sw : A → ℕ) (old : Fin E → Fin C) (gap desc : ℕ) (c : Fin C) :
    DataSlabs.size (Sum.elim (Sum.elim sc id) old)
        (Sum.elim (Sum.elim sw (fun _ : Fin C => gap)) (fun _ : Fin E => desc)) c =
      DataSlabs.size sc sw c + gap + ∑ j, if old j=c then desc else 0 := by
  rw [← reservedSize sc sw gap c]
  change (∑ v : (A ⊕ Fin C) ⊕ Fin E, if Sum.elim (Sum.elim sc id) old v = c
    then Sum.elim (Sum.elim sw (fun _ => gap)) (fun _ => desc) v else 0) = _
  rw [Fintype.sum_sum_type]
  rfl

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1400000 in
/-- The reached physical scalar and packet frames plus the retained terminal
geometry determine the writer's real pointers and all receiving slots.
Its size counts the descriptions delivered to the specified cell. -/
noncomputable def signedSlottedWriter {D s p depth k b w d : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {σ : Type*} [Fintype σ] (task : SignedTaskArena.Layout) (dir : Directory.Layout)
    (N : Network D P bits) (cell : N.Site → Fin task.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (F : Fields s task.cube.cables p task.cube.cells depth k b σ) (x : σ → Bool)
    (net : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x) (ids : ∀ c, (F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ t, bits (live t)=dir.block) (arena : StartupArena) (u : Fin arena.teams)
    (slot : ℕ) (packet : ReferencePacket w d) (other : Arg → Word w) (origin gap : ℕ)
    {f : BroadcastFrame} {advice : AdviceLayout} {hdr : List Bool} {z : Bank w} {saved profile mid : Memory w}
    (guess : ℕ → Bool) :
    let B := arena.operands u slot packet
    let args := core (withDemandBase (task.routeBank arena.frame other) arena.next) origin task.cube.cables task.cube.cells
    let pub := B.bank args
    let pl := privateLayout arena.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
    let lo := (bases origin task.cube.cables task.cube.cells dir.entries).livePairs
    let sc := Sum.elim (fun v : SuppliedWord N cell => v.1) (id : Fin task.cube.cells → Fin task.cube.cells)
    let sw := Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)
    let si := reserveID (C := task.cube.cells) (suppliedID N cell edgeID portID)
    B.Fits w → arena.next ≤ origin → arena.next < 2^w → task.cube.records < 2^w →
    (packet.extension (41 : Fin 81)).val = task.cube.hostDirectory →
    arena.next+7*dir.candidates ≤ task.cube.header.header →
    dir.teams=arena.teams → dir.processors=arena.processors → dir.literal=arena.literal → 0<dir.fields →
    dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2) → dir.DestinationBounds →
    (∀ c, suppliedSize N cell c+gap+(∑ j, if cell (original j)=c then dir.description else 0) ≤ task.cube.cellStride) →
    ∀ {fields : Pins.ProcessorFields B.layout}, JointHeader.BootHeaderState fields f advice packet pub hdr z saved →
    (∀ j < arena.next, profile j=Pins.preparedMemory B.layout guess saved B.layout.count j) →
    Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings profile) →
    pl.Fits w (readings profile) → pl.Image (readings profile) dir.entries (readings mid) →
    SlottedWriter task.cube dir (Directory.ISA.placement (readings mid) pl.raw) (Directory.ISA.placement (readings mid) lo)
      B.layout pub mid arena.next (Sum.elim sc (cell ∘ original)) (numbered si)
      (Sum.elim sw (fun _ => dir.description)) := by
  intro B args pub pl lo sc sw si fits originLo nextFit recordsFit host rawRoom dt dp dl fieldsPos tail bound
    cap fields boot resident img fit place
  have base : (pub 0).val=arena.frame := B.frameBase_word args fits
  have pointers := slotted_dataFrame task arena u slot packet other origin task.cube.cables task.cube.cells dir.entries
    dir.description gap guess originLo nextFit recordsFit host fits boot resident place
  have placed := img.networkPlacement N cell aux siteID edgeID portID F net ids wireFit dir original live liveWidth
    arena.frame origin gap (readings profile) (readings mid) place fit
  have sep := task.cube.separated
  have headLow : task.cube.header.header ≤ task.cube.packetEnd := by
    unfold CubeArena.Layout.packetEnd CubeHeaderInstall.bankStop CubeHeaderInstall.Inputs.packetBase; omega
  have upto : arena.next ≤ task.cube.pairBase := by omega
  have lower : arena.frame+112 ≤ arena.next := by
    dsimp only [StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]; omega
  refine ⟨pointers.1,?_,?_,?_,dt,fieldsPos,tail,Nat.zero_lt_of_lt u.isLt,dp,dl,?_,?_,placed,bound,?_⟩
  · rw [base]
    exact pointers.2
  · rw [base]; exact lower
  · have len := dir.directory_length_le (Directory.ISA.placement (readings mid) pl.raw) (Directory.ISA.placement (readings mid) lo)
    omega
  · have layout : B.layout.stride = arena.stride := by
      dsimp only [B, StartupArena.operands, Pins.Layout.stride, Pins.Layout.offset, StartupArena.stride]; omega
    rw [layout]
    exact (show arena.frame ≤ arena.next by omega).trans upto
  · change arena.ibase+arena.count ≤ task.cube.pairBase
    exact (show arena.ibase+arena.count ≤ arena.next by unfold StartupArena.next StartupArena.hbase; omega).trans upto
  · intro c
    rw [placedSize, dataSlabs_size]
    exact cap c

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedDemandPublication.lean
section

/-! # The actual signed demand publication and its slotted writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank
open scoped Classical BigOperators

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
/-- The same true terminal image produces the two native publication runs, their
time bound, their exact final RAM, and the bounded sparse writer for this team.
The global addressing extent and the local cell stride can be charged separately. -/
theorem signed_publication {D s p depth k b w d : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {σ : Type*} [Fintype σ] (task : SignedTaskArena.Layout) (dir : Directory.Layout)
    (N : Network D P bits) (cell : N.Site → Fin task.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (F : Fields s task.cube.cables p task.cube.cells depth k b σ) (x : σ → Bool)
    (net : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x) (ids : ∀ c, (F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ t, bits (live t)=dir.block) (arena : StartupArena) (u : Fin arena.teams)
    (slot : ℕ) (packet : ReferencePacket w d) (other : Arg → Word w) (origin gap : ℕ)
    {f : BroadcastFrame} {advice : AdviceLayout} {hdr : List Bool} {z : Bank w} {saved profile : Memory w}
    (guess : ℕ → Bool) (extent : ℕ) (mac : TeamOpcode.Macros w 8) (reg : Bank w) :
    let B := arena.operands u slot packet
    let args := core (withDemandBase (task.routeBank arena.frame other) arena.next) origin task.cube.cables task.cube.cells
    let pub := B.bank args
    let pl := privateLayout arena.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
    let lo := (bases origin task.cube.cables task.cube.cells dir.entries).livePairs
    let sc := Sum.elim (fun v : SuppliedWord N cell => v.1) (id : Fin task.cube.cells → Fin task.cube.cells)
    let sw := Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)
    let si := reserveID (C := task.cube.cells) (suppliedID N cell edgeID portID)
    B.Fits w → arena.next+7*dir.candidates ≤ origin → task.cube.records < 2^w →
    (packet.extension (41 : Fin 81)).val = task.cube.hostDirectory →
    arena.next+7*dir.candidates ≤ task.cube.header.header →
    dir.teams=arena.teams → dir.processors=arena.processors → dir.literal=arena.literal → dir.link=arena.link → 0<dir.fields →
    dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2) → dir.DestinationBounds →
    (∀ c, suppliedSize N cell c+gap+(∑ j, if cell (original j)=c then dir.description else 0) ≤ task.cube.cellStride) →
    ∀ {fields : Pins.ProcessorFields B.layout}, JointHeader.BootHeaderState fields f advice packet pub hdr z saved →
    (∀ j < arena.next, profile j=Pins.preparedMemory B.layout guess saved B.layout.count j) →
    Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings profile) →
    Header arena.frame origin task.cube.cables task.cube.cells dir.entries (readings profile) →
    DirectoryHeader dir arena.frame profile →
    let controls := controlsBase origin task.cube.cables task.cube.cells dir.entries (dir.teams*dir.sites)
    readings profile (arena.frame+92) = controls → readings profile (controls+8) = gap →
    controls+8 < 2^w → 0 < dir.teams → dir.processors ≤ dir.sites → dir.entries ≤ dir.teams*dir.sites →
    (∀ c, suppliedSize N cell c+gap+dir.entries*dir.description ≤ extent) →
    Directory.ISA.wordBound (Directory.ISA.placementBound dir pl.raw lo extent) < 2^w →
    ∃ (es fs : List (TeamRAM.Event w)) (r₁ r₂ : Bank w) (mid : Memory w),
      let pp := Directory.ISA.placement (readings mid) pl.raw
      let lp := Directory.ISA.placement (readings mid) lo
      let final := Directory.ISA.publish mid arena.frame arena.next (dir.directory pp lp)
      Runs pub mac PrivatePlacement.program reg profile es r₁ mid ∧
      pl.Fits w (readings profile) ∧ pl.Image (readings profile) dir.entries (readings mid) ∧
      Runs pub mac Directory.ISA.program r₁ mid fs r₂ final ∧
      Runs pub mac (.seq PrivatePlacement.program Directory.ISA.program) reg profile (es++fs) r₂ final ∧
      traceCost (es++fs) ≤ deliveryScanTicks dir.entries dir.teams dir.sites ∧
      (∀ e ∈ es++fs, e.choices = [] ∧ e.sign = .plus) ∧
      ∃ writer : SlottedWriter task.cube dir pp lp B.layout pub mid arena.next (Sum.elim sc (cell ∘ original))
        (numbered si) (Sum.elim sw (fun _ => dir.description)), ∀ key,
          writer.placement.key key = key.elim Sum.inr (fun j => Sum.inl (Sum.inl (suppliedPort N cell (live j)))) := by
  intro B args pub pl lo sc sw si fits reserve recordsFit host rawRoom dt dp dl link fieldsPos tail bound
    localCap fields boot resident img header directory controls ptr gapAt controlRoom teams sites originals globalCap enough
  have same : (pub 0).val = arena.frame := B.frameBase_word _ fits
  have start : arena.frame+112 ≤ arena.next := by
    dsimp [StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]
    omega
  have prior : arena.next ≤ origin := (Nat.le_add_right ..).trans reserve
  have low : lo ≤ controls := by dsimp only [lo,controls,controlsBase]; omega
  have o : origin ≤ lo := by dsimp only [lo,bases]; omega
  have nextFit : arena.next < 2^w := (prior.trans (o.trans low)).trans_lt (by omega)
  let live₀ := live ∘ finProdFinEquiv.symm
  let num := Directory.ISA.placementBound dir pl.raw lo extent
  have small : num < 2^w := by
    refine lt_of_le_of_lt ?_ enough
    change num ≤ Directory.ISA.wordBound num
    unfold Directory.ISA.wordBound
    nlinarith [Nat.zero_le (num^4),Nat.zero_le (num^3),Nat.zero_le (num^2)]
  have extentRoom : extent < 2^w := (show extent ≤ num by dsimp only [num,Directory.ISA.placementBound]; omega).trans_lt small
  have frameRoom : arena.frame+92 < 2^w := by omega
  have fr := (resident_frames arena u slot packet guess same boot resident).1
  have dims : dir.teams=B.layout.teams ∧ dir.processors=B.layout.processors ∧
      dir.literal=B.layout.literal ∧ dir.link=B.layout.link := ⟨dt,dp,dl,link⟩
  obtain ⟨shape,base⟩ := decoded_demand_header dir B (task.routeBank arena.frame other) arena.next origin
    task.cube.cables task.cube.cells profile dims fits nextFit fieldsPos fr (same ▸ directory)
  have ready := img.privateFit N cell aux siteID edgeID portID F net ids wireFit original live₀ arena.frame origin
    dir.description gap (readings profile) frameRoom (ptr ▸ controlRoom) (low.trans_lt (by omega))
    (fun c => (globalCap c).trans_lt extentRoom)
  have made := img.publish_directory dir N cell aux siteID edgeID portID F net ids wireFit original live₀ origin
    arena.next gap extent pub mac reg profile (same ▸ header) shape base (by rw [same,ptr]; exact gapAt)
    (by rw [same,ptr]; exact controlRoom) (by rw [same]; omega) reserve bound teams fieldsPos sites originals globalCap enough
  rw [same] at made
  obtain ⟨es,fs,r₁,r₂,mid,first,middle,second,both,cost,events⟩ := made
  refine ⟨es,fs,r₁,r₂,mid,first,ready,middle,second,both,cost,events,?_⟩
  refine ⟨signedSlottedWriter task dir N cell aux siteID edgeID portID F x net ids wireFit original live liveWidth
    arena u slot packet other origin gap guess fits prior nextFit recordsFit host rawRoom dt dp dl fieldsPos tail
    bound localCap boot resident img ready middle,?_⟩
  intro key
  cases key <;> rfl

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedPublicationFields.lean
section

/-! # The true combined signed reference packet supplies the demand publisher's inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots
open Packing RoutingOutputs DiagonalResidueRAM GeometryAdvice
open scoped Classical

/-- The global demand-table address bound covers each scalar in the directory
frame, including the occupied extent and the supplied-bit block length. -/
theorem publication_dimensions {w : ℕ} (dir : Directory.Layout) (pb lb extent : ℕ)
    (fields : dir.fields≤2) (wordFit : 1<2^w)
    (room : Directory.ISA.wordBound (Directory.ISA.placementBound dir pb lb extent) < 2^w) :
    dir.entries < 2^w ∧ dir.sites < 2^w ∧ dir.block < 2^w ∧ dir.description < 2^w ∧ dir.fields-1 < 2^w := by
  let M := Directory.ISA.placementBound dir pb lb extent
  have small : M < 2^w := by
    apply lt_of_le_of_lt _ room
    change M ≤ Directory.ISA.wordBound M
    unfold Directory.ISA.wordBound
    nlinarith [Nat.zero_le (M^4),Nat.zero_le (M^3),Nat.zero_le (M^2)]
  dsimp only [M,Directory.ISA.placementBound,Directory.Layout.candidates] at small
  omega

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
/-- Read the actual host address, complete directory dimensions and geometry
control bank from the single combined signed extension on this returning pin.
All 31 ordinary operands and the booked pair/host intervals use the original
native bootstrap and the same live geometry directory. -/
theorem signed_publication_fields {w d : ℕ} (task : SignedTaskArena.Layout) (dir : Directory.Layout)
    (arena : StartupArena) (u : Fin arena.teams) (slot : ℕ) (packet : ReferencePacket w d)
    (other : Arg → Word w) (old : Fin 81 → Word w)
    (origin raw team subtotalWidth fresh reserve gates outputs width off ell extent : ℕ)
    (guess : ℕ → Bool) {f : BroadcastFrame} {advice : AdviceLayout} {hdr : List Bool}
    {z : Bank w} {saved after : Memory w} :
    let B := arena.operands u slot packet
    let args := withDemandBase (task.routeBank arena.frame other) arena.next
    let pub := B.bank (core args origin task.cube.cables task.cube.cells)
    let live := dir.teams*dir.sites
    let controls := controlsBase origin task.cube.cables task.cube.cells dir.entries live
    let addr := bases origin task.cube.cables task.cube.cells dir.entries
    packet.extension = signedProfileExtension task old dir origin task.cube.cables task.cube.cells raw team
      subtotalWidth fresh reserve gates outputs width off ell →
    controls+8 < 2^w → 1<2^w → dir.fields≤2 → task.cube.stop < 2^w →
    Directory.ISA.wordBound (Directory.ISA.placementBound dir addr.privatePairs addr.livePairs extent) < 2^w →
    B.Fits w → ∀ {F : Pins.ProcessorFields B.layout}, JointHeader.BootHeaderState F f advice packet pub hdr z saved →
    (∀ i < arena.next, after i=Pins.preparedMemory B.layout guess saved B.layout.count i) →
    Header arena.frame origin task.cube.cables task.cube.cells dir.entries (readings after) ∧
      readings after (arena.frame+92)=controls ∧ DirectoryHeader dir arena.frame after ∧
      (packet.extension (41 : Fin 81)).val=task.cube.hostDirectory := by
  intro B args pub live controls addr installed ctrl word fields cubeFit room fits F boot resident
  have packed := installed.trans (signedProfileExtension_geometry task old dir origin task.cube.cables
    task.cube.cells raw team subtotalWidth fresh reserve gates outputs width off ell)
  have frame := routing_header arena u slot packet args _ origin task.cube.cables task.cube.cells dir.entries live
    reserve gates outputs width off ell guess fits (by change controls < 2^w; omega) packed boot resident
  obtain ⟨header,ptr,dimensions⟩ := routing_directory _ dir frame
    (publication_dimensions dir addr.privatePairs addr.livePairs extent fields word room)
  refine ⟨header,ptr,dimensions,?_⟩
  rw [installed]
  change task.cube.hostDirectory % 2^w = task.cube.hostDirectory
  apply Nat.mod_eq_of_lt
  have start : task.cube.hostDirectory ≤ task.cube.records := by unfold CubeArena.Layout.records; omega
  have pair : task.cube.records ≤ task.cube.pairBase := by unfold CubeArena.Layout.pairBase TableLayout.reserveEnd; omega
  exact (start.trans (pair.trans (show task.cube.pairBase ≤ task.cube.stop by
    unfold CubeArena.Layout.stop CubeArena.Layout.cellBank; omega))).trans_lt cubeFit

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedScheduleWords.lean
section

/-! # Schedule parameters read from the real published signed directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots RoutingISA.LocalRow
open Packing RoutingOutputs DiagonalResidueRAM GeometryAdvice BorderVNP.Cube

set_option maxRecDepth 6000 in
/-- The placement and directory opcodes preserve the original geometry frame;
the count consumed by the chooser is exactly the length of the array they wrote.
The original signed bootstrap supplies its product-label alphabet at frame 56. -/
theorem signed_published_label_layout {w : ℕ} (task : SignedTaskArena.Layout) (dir : Directory.Layout)
    (frame origin next gap : ℕ) (profile placed : Memory w) (pp lp : ℕ → ℕ × ℕ)
    (old : Fin 81 → Word w) (raw team subtotal fresh reserve gates outputs width off ell : ℕ)
    (pub : Arg → Word w) (f : BroadcastFrame) (hdr : List Bool) :
    let ar := task.cube
    let pl := privateLayout frame origin ar.cables ar.cells dir.entries dir.description gap
    let rows := dir.directory pp lp
    let out := Directory.ISA.publish placed frame next rows
    let l := LabelIndex.layout frame (readings out)
    (pub 0).val=frame → frame+112 ≤ next → next+7*dir.candidates ≤ origin → origin < 2^w →
    0 < ar.header.d → 0 < ar.header.blocks → ar.stop < 2^w →
    Header frame origin ar.cables ar.cells dir.entries (readings profile) →
    pl.Image (readings profile) dir.entries (readings placed) →
    BootPins pub f (signedProfileExtension task old dir origin ar.cables ar.cells raw team subtotal fresh reserve
      gates outputs width off ell) hdr out →
    l.cells=ar.cells ∧ l.cableCount=ar.cables ∧ l.deliveryCount=rows.length ∧ l.labels=ar.alphabet := by
  intro ar pl rows out l same low span endFit symbols blocks fit header slots boot
  have keep {j : ℕ} (hj : j<112) (skip : j≠9) : readings out (frame+j)=readings profile (frame+j) := by
    have first := CableTriples.published_outside placed frame next rows (frame+j) (by omega) (Or.inl (by omega))
    have before := slots.outside (frame+j) (fun i _ => by dsimp only [pl,privateLayout,bases]; omega)
      (by dsimp only [pl,privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied]; left; omega)
    exact (congrArg Fin.val first).trans before
  have count : rows.length < 2^w := by
    have := dir.directory_length_le pp lp
    dsimp only [rows]
    omega
  have product := (bootScalars_of_arena ar w symbols blocks fit).2
  have lab := congrArg Fin.val (boot.extension (25 : Fin 81))
  rw [same] at lab
  change readings out (frame+31+25)=ar.alphabet % 2^w at lab
  refine ⟨(keep (by decide : 11<112) (by decide)).trans header.cells,
    (keep (by decide : 7<112) (by decide)).trans header.edges,?_,?_⟩
  · change (Directory.ISA.publish placed frame next rows (frame+9)).val=_
    rw [Directory.ISA.publish,Function.update_self]
    exact Nat.mod_eq_of_lt count
  · change readings out (frame+56)=ar.alphabet
    simpa only [Nat.add_assoc] using lab.trans (Nat.mod_eq_of_lt product)

/-- Even the largest raw declaration fits the decoder's two logarithmic width
fields. Both widths are paid by the same cube arena used by the signed route. -/
theorem signed_decoder_widths {w : ℕ} (ar : CubeArena.Layout) (saved : ℕ) (symbols : 2 ≤ ar.header.d)
    (blocks : 0 < ar.header.blocks) (axes : ar.header.a=ar.n+1) (fit : ar.stop < 2^w) :
    (ar.header.decoder saved).cw ≤ w ∧ (ar.header.decoder saved).rw ≤ w := by
  have sym : 0<ar.header.d := by omega
  have product := (bootScalars_of_arena ar w sym blocks fit).2
  have a : ar.header.a ≤ 2^w := by
    rw [axes]
    have pow := Nat.pow_le_pow_left symbols (ar.n+1)
    have base : ar.n+1 < 2^(ar.n+1) := Nat.lt_two_pow_self
    omega
  have c : ar.header.cap+1 ≤ ar.pairStride := by unfold CubeArena.Layout.pairStride; omega
  have positive : 0 < ar.header.d^2 := Nat.pow_pos sym
  have stride : ar.pairStride ≤ ar.header.d^2*ar.pairStride := Nat.le_mul_of_pos_left _ positive
  have room : ar.header.d^2*ar.pairStride ≤ ar.stop := by unfold CubeArena.Layout.stop CubeArena.Layout.cellBank; omega
  exact ⟨Nat.clog_le_of_le_pow a,Nat.clog_le_of_le_pow (c.trans (stride.trans (room.trans fit.le)))⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPreparedBroadcastGuards.lean
section

/-! # Raw declaration checks on a signed pre-call path at its published directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally LocalRow CubeArena CubeHeaderInstall
open TeamContraction TeamContraction.JointHeader TeamContraction.ProcessorSlots Transmission DiagonalResidueRAM
open CellMacro.Generator PackedHistoryCircuit

variable {w n k : ℕ} {pub : Arg → Word w} {baseMac : TeamOpcode.Macros w 8} {gen : Fragment IO}
    {s : Bank w} {initial : Memory w} {trace out saved} (f : BroadcastFrame)
variable (boot : Runs pub (CompactMachine.install gen n baseMac) bootHeader s initial trace out saved) (stable : f.Stable (readings out))
    (positive : (saved f.dst).val ≠ 0)
    (pinRun : (Fin k → Bool) ≃ Pins.Return pub (CompactMachine.install gen n baseMac) (Function.update out 10 (saved f.dst)) saved)
    (pinChoices : ∀ v, (pinRun v).val.1.flatMap TeamRAM.Event.choices = List.ofFn v)
    (profile : (Fin k → Bool) ≃ Returns (withStartup pinGeometry) pub (CompactMachine.install gen n baseMac) s initial)
    (readChoices : ∀ v, (profile v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v)
variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pins : Pins.Layout} {slotted : Memory w} {base : ℕ}
    {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {widths : I → ℕ}
    (P : SlottedWriter ar D pp lp pins pub slotted base cell id widths)
    (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (rawDecl : Broadcast ar.n ar.header.d ar.header.cap)
    (R X : ℕ)
    (room : PinnedRawInput (ar := ar) (D := D) (pp := pp) (lp := lp) (pub := pub) (slotted := slotted) (base := base)
      f old fresh gates outputs width off ell controls G claims pad rawDecl R X)
local notation3 (prettyPrint := false) "published" => Packing.Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp)
local notation3 (prettyPrint := false) "mac" => CompactMachine.install gen n baseMac

include P room boot stable positive pinChoices readChoices in
/-- A complete pinned native preparation on an arbitrary raw cube broadcast
passes the physical range, minimum and load checks at its actual published
slotted writer, even if the remaining private tests fail. -/
theorem prepared_raw_guards (table : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (v : Fin k → Bool)
    (prep : SignedPreps table pub baseMac gen n _ saved pinRun v)
    {events : List (TeamRAM.Event w)} {reg : Bank w}
    (directory : Runs pub mac (.seq PrivatePlacement.program Packing.Directory.ISA.program)
      (profile v).val.2.1 (profile v).val.2.2 events reg published) :
    declarationInRange rawDecl ∧ declaredMinimum rawDecl ∧ ∃ tr mid selected,
      Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg published tr mid selected ∧
      (∀ j < ar.publicBase, readings selected j=readings published j) ∧
      capacities (weightLayout ar (pub 0).val (readCode (ar.n+1) rawDecl.1)) (teamLayout ar R) X
        (powerHeaderImage ar f.dst (readings selected)) := by
  let stages := (visitsEquiv table pub mac (pinRun v).val.2.1 (pinRun v).val.2.2).symm prep
  obtain ⟨_,run,silent⟩ := pinnedPublicationRun f boot stable positive pinRun pinChoices profile readChoices v
    stages.profile directory
  exact raw_guards P f old fresh gates outputs width off ell controls G claims pad rawDecl R X room run silent stages.profile

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPublishedSourceWindows.lean
section

/-! # The uniform phase windows on the actual signed publication and arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales RoutingISA RoutingISA.Evaluator RoutingISA.LocalRow ScheduleClock _root_.OAI.Computability.BorderVNP.Cube CubeArena
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E d Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra}

set_option maxRecDepth 5000 in
/-- The real four published size words, selected cube address space, and the
physical packet and reader charges put all five signed phases within their
uniform budgets. The history, cell descriptions and actual route image are
chosen only after the length threshold. -/
theorem JointSchedule.eventually_published_source_windows (b : JointSchedule s (E+1) d Q A B j)
    (degree fixed emitted H : ℕ) (exponent : E+2≤degree) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let w := b.physical.word n
      let ξ := (s.τ:ℝ)/5
      let X := exterior ξ r n
      let a := cube.pred+1
      let bitWidth := Tally.selectorWidth cube.pred cube.copies cube.h
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      let J := (epochCopies S)^T*V
      let P := RoutingISA.Evaluator.publicWork a s.α r n R
      let windows := s.signedWindows degree (512*(a+bitWidth+1)) fixed emitted H n r
      ∀ (desc base reserve k outputs field : ℕ),
        let dir := ExternalSew.freeDirectory (b.physical.teamsPred n) r (literal s.α n) (b.physical.link n)
          V (blockWidth (r*n) V) J desc
        let sizes := selectedSizes base (Cube.alphabet s.α n) (R*X) cells cables dir.candidates R r n reserve
        let ar := sizes.selected cube.pred cube.b cube.h cube.copies cube.width
        ∀ pp lp, ∀ (frame saved axis words core powers rectangle reader : ℕ) (after : ℕ → ℕ),
          let rows := dir.directory pp lp
          let l := LabelIndex.layout frame after
          let g := weightLayout ar frame axis
          let t := teamLayout ar (b.physical.teamsPred n)
          let h := ar.header.decoder saved
          let geo := GeometryAdviceRate.ticks k reserve outputs field w
          let costs := phaseCharges core geo fixed R V J cells J (descriptorTicks l after (ar.alphabet-1) a g t)
            (declarationTicks h cube.pred bitWidth) cables (ar.alphabet^2+X+1) emitted H w words powers X rectangle reader
          ar.stop < 2^w → l.cells=ar.cells → l.cableCount=ar.cables → l.deliveryCount=rows.length → l.labels=ar.alphabet →
          (w+1)*words≤⌈P⌉₊ → outputs≤⌈P⌉₊ → (geo:ℝ)≤P → cells≤outputs → J≤outputs →
          powers≤r*logWidth r n → rectangle+reader≤r →
          core≤2048*(X+(R+1)^3+(rows.length+ar.header.d.choose 2)+r+1) →
          costs.core≤windows.core ∧ costs.before≤windows.before ∧ costs.argumentsCalls≤windows.argumentsCalls ∧
            costs.finish≤windows.finish ∧ costs.reader≤windows.reader := by
  let bits := Tally.selectorWidth cube.pred cube.copies cube.h
  have paid := b.eventually_signed_source_windows degree bits (signedRowConstant D) fixed emitted H exponent
  filter_upwards [b.eventually_signed_schedule_counts,b.eventually_cube_primitives cube,b.eventually_lengths 0,paid]
    with n counts primitive sizes₀ run
  intro r R w ξ X a bitWidth start V T cells cables J P windows desc base reserve k outputs field dir sizes ar
    pp lp frame saved axis words core powers rectangle reader after rows l g t h geo costs room
    nativeCells nativeCables nativeDeliveries nativeLabels wordCost outputCost geometry capCells capJ
    paidPowers paidReader paidRoute
  let Z := Routing.labelCount a s.α n
  obtain ⟨_,_,_,_,_,jCap,nTeams,all⟩ := counts
  have labels : l.labels=Z := nativeLabels
  have symbols : 2 ≤ ar.header.d := (show 2 ≤ R from (Nat.le_succ 2).trans sizes₀.teams.1).trans nTeams
  have sys : 1 ≤ Z := Nat.one_le_pow _ _ (show 1 ≤ ar.header.d from by omega)
  have included : g.groups≤l.labels := by
    rw [nativeLabels]
    change ar.header.d ≤ ar.header.d^a
    exact Nat.le_self_pow (by change cube.pred+1≠0; omega) _
  have decoder := PackedHistoryCircuit.signed_decoder_widths ar saved symbols primitive.2.2.2.2.2.1 rfl room
  have total := (all desc).2 pp lp
  have actual := run words k reserve outputs field J cells J core powers rectangle reader l after g t h
    (by rw [nativeCells,nativeCables,nativeDeliveries]; exact total) labels sys nativeCells.symm rfl nTeams included
    rfl rfl decoder.1 decoder.2 wordCost outputCost geometry jCap capCells capJ paidPowers paidReader
    (by rw [nativeDeliveries]; exact paidRoute)
  rw [nativeCables] at actual
  exact actual

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPublishedArgumentWindow.lean
section

/-! # Paying for the argument phase of the selected signed evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales RoutingISA RoutingISA.Evaluator RoutingISA.LocalRow ScheduleClock _root_.OAI.Computability.BorderVNP.Cube CubeArena
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E d Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra}

open private logWidth_pos from OAI.Computability.BorderVNP.PackedCellAddressScatter

/-- The threshold precedes all substituted input bytes, public geometry
outputs and received rows. The actual emitter pays the two packet sections
and both control directories; the counted power positions can be any part
of one stretched batch. -/
theorem JointSchedule.eventually_published_argument_window (b : JointSchedule s (E+1) d Q A B j)
    (degree fixed emitted H : ℕ) (exponent : E+2≤degree) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let w := b.physical.word n
      let X := exterior ((s.τ:ℝ)/5) r n
      let a := cube.pred+1
      let bitWidth := Tally.selectorWidth cube.pred cube.copies cube.h
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
      let cables := (boundary S start T).edges+4*(R*V)
      let J := (epochCopies S)^T*V
      let P := RoutingISA.Evaluator.publicWork a s.α r n R
      let windows := s.signedWindows degree (512*(a+bitWidth+1)) fixed emitted H n r
      ∀ desc base reserve gates field p q live controls,
        let dir := ExternalSew.freeDirectory (b.physical.teamsPred n) r (literal s.α n) (b.physical.link n)
          V (blockWidth (r*n) V) J desc
        let sizes := selectedSizes base (Cube.alphabet s.α n) (R*X) cells cables dir.candidates R r n reserve
        let ar := sizes.selected cube.pred cube.b cube.h cube.copies cube.width
        let outputs := PackedHistoryCircuit.TerminalCells.signedGridOutputCount cables cells J live controls (CellPacketGeometry.Total p q)
        ∀ pp lp frame axis powers (after : ℕ → ℕ),
          let rows := dir.directory pp lp
          let l := LabelIndex.layout frame after
          let g := weightLayout ar frame axis
          let t := teamLayout ar (b.physical.teamsPred n)
          ar.stop < 2^w → l.cells=ar.cells → l.cableCount=ar.cables → l.deliveryCount=rows.length → l.labels=ar.alphabet →
          1≤field → (GeometryAdviceRate.ticks gates reserve outputs field w : ℝ)≤P → powers≤r →
          fixed+argumentDirectory ar.cells J+32*descriptorTicks l after (ar.alphabet-1) a g t+
            (82*l.cableCount+emitted*(ar.alphabet^2+X+1))+cellWork w (2^p+2^q) powers X ≤ windows.argumentsCalls := by
  filter_upwards [b.eventually_published_source_windows cube degree fixed emitted H exponent,
    b.eventually_word_capacity 1 1,eventually_ge_atTop 1] with n windowsAt word npos
  intro r R w X a bitWidth start V T cells cables J P windows desc base reserve gates field p q live controls
    dir sizes ar outputs pp lp frame axis powers after rows l g t room cellCount cableCount deliveryCount labels
    fieldPos geometry powerCap
  have logPos := logWidth_pos npos (stretch_one b.ρ n)
  have wPos : 1≤w := logPos.trans word.1
  have measured := signed_emitted_and_report_words (reportWords:=0) wPos fieldPos (by simp) geometry
  have words : (w+1)*(2^p+2^q)≤⌈P⌉₊ := by simpa using measured.1
  have cellsOut : cells≤outputs := by unfold outputs PackedHistoryCircuit.TerminalCells.signedGridOutputCount; omega
  have originalsOut : J≤outputs := by unfold outputs PackedHistoryCircuit.TerminalCells.signedGridOutputCount; omega
  have powersFit := powerCap.trans (Nat.le_mul_of_pos_right r logPos)
  have bound := windowsAt desc base reserve gates outputs field pp lp frame 0 axis (2^p+2^q) 0 powers 0 0 after
    room cellCount cableCount deliveryCount labels words measured.2 geometry cellsOut originalsOut powersFit (by omega) (Nat.zero_le _)
  have result := bound.2.2.1
  change fixed+argumentDirectory cells J+32*descriptorTicks l after (ar.alphabet-1) a g t+
    (82*cables+emitted*(ar.alphabet^2+X+1))+cellWork w (2^p+2^q) powers X ≤ windows.argumentsCalls at result
  rw [cableCount]
  exact result

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalDecodedPrefixOwnership.lean
section

/-! # Recovering every native prefix from the prepared history decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM CellMacro.Generator BorderVNP.Cube
variable {R n w axes box lanes choices symbols : ℕ} {X : Type}
    {id : TableEntry axes box lanes choices symbols → ℕ} {gen : Fragment IO}
    (U : X → Fin (R+1) → PinStart gen n w)

private theorem prefix_ext {S : PinStart gen n w} {a b : S.Prefix id}
    (pins : List.ofFn a.1=List.ofFn b.1) (returns : a.2.val=b.2.val) : a=b := by
  obtain ⟨i,v⟩ := a
  obtain ⟨j,z⟩ := b
  obtain rfl : i=j := List.ofFn_injective pins
  exact congrArg (Sigma.mk i) (Subtype.ext returns)

/-- The exterior, raw pin word and chronological machine return determine the whole native prefix tuple. -/
theorem joint_prefix_ext {a b : Σ x : X,(u : Fin (R+1)) → (U x u).Prefix id}
    (wire : a.1=b.1) (pins : ∀ u, List.ofFn (a.2 u).1=List.ofFn (b.2 u).1)
    (returns : ∀ u, (a.2 u).2.val=(b.2 u).2.val) : a=b := by
  obtain ⟨x,p⟩ := a
  obtain ⟨y,t⟩ := b
  change x=y at wire
  subst y
  apply congrArg (Sigma.mk x)
  exact funext fun u => prefix_ext (pins u) (returns u)

end RoutingISA.Evaluator.PinStart

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (gen : Fragment IO) (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B)

/-- Restore the actual entire native tuple underlying a decoded history. The same exterior and each
team's actual pin and full chronological return are retained. This lets predicates on the complete
owned visit and all subsequent report stages use the returned source tuple directly. -/
theorem PreparedHistoryDecoder.bare_restored (i : Fin d → Bool) (q : Hist) (v : Route q)
    (claim : Fin ((R+1)*dim*tally) → Bool) (rows : Report i q v) :
    let source := (routed i q claim).symm ⟨v,rows⟩
    let x := (headers).symm ⟨(⟨code q,source.1,claim⟩ : Fields),source.2.1⟩
    let actual := fun u => (⟨(G.jointGuess ib hb sb).symm i u, source.2.2 u⟩ : (B x u).start.Prefix id)
    (decoder.bare Route Report routed).val.symm ⟨i,q,v,claim,rows⟩ = ⟨x,actual⟩ := by
  intro source x actual
  have h := (decoder.bare Route Report routed).property i q v claim rows
  apply PinStart.joint_prefix_ext (id:=id) U
  · exact Subtype.ext h.1
  · exact fun u => (h.2 u).2
  · exact fun u => (h.2 u).1

/-- Forgetting support on the restored tuple gives precisely the complete physical bare return
at the same decoded fields, on every team simultaneously. -/
theorem PreparedHistoryDecoder.supported_bare_symm
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ active ext}) (u : Fin (R+1)),
      let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id gen n (pub u) mac node.start.bank node.memory node.pins node.used limit)
    (f : PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report) :
    let P := PinStart.positivePrefixes U (fun y => PinStart.preCallSupport_iff (id:=id) U y.val y.property)
      (supportedTeam id B limit burst room next) (supportedTeam_start id B limit burst room next)
    P ((decoder.supported limit burst room next Route Report routed).val.symm f) =
      (decoder.bare Route Report routed).val.symm f := by
  intro P
  apply (decoder.bare Route Report routed).val.injective
  rw [Equiv.apply_symm_apply]
  exact (decoder.supported_apply limit burst room next routed _).symm.trans (Equiv.apply_symm_apply _ f)

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalIssuedPrefixInputs.lean
section

/-! # Issued physical inputs on every bare and supported native tuple -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (gen : Fragment IO) (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {gen id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "Bare" =>
  ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id))
local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
local notation3 (prettyPrint := false) "decode" => (decoder.bare Route Report routed).val

/-- Reindex a physical receipt from each original issued report tuple to all
chronological pre-call tuples. The dependent carrier may refer to the team
states, returned RAM, complete report tape and any source produced there. -/
noncomputable def PreparedHistoryDecoder.issuedInputs (Data : Bare → Sort*)
    (assembled : ∀ f : Issued, Data ((decode).symm f)) (z : Bare) : Data z :=
  (Equiv.piCongrLeft' Data decode).symm assembled z

/-- The construction retains the source value and its dependent physical
witnesses at the exact inverse image of the issued fields. -/
theorem PreparedHistoryDecoder.issuedInputs_symm (Data : Bare → Sort*)
    (assembled : ∀ f : Issued, Data ((decode).symm f)) (f : Issued) :
    decoder.issuedInputs routed Data assembled ((decode).symm f)=assembled f :=
  congrFun ((Equiv.piCongrLeft' Data decode).apply_symm_apply assembled) f

variable (limit burst : ℕ) (privateSize : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ PinStart.preCallSupport (fun x u => (B x u).start) id ext}) (u : Fin (R+1)),
      let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id gen n (pub u) (TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)) node.start.bank node.memory node.pins node.used limit)
local notation3 (prettyPrint := false) "forget" =>
  PinStart.positivePrefixes U (fun x => PinStart.preCallSupport_iff (id:=id) U x.val x.property)
    (supportedTeam id B limit burst privateSize next) (supportedTeam_start id B limit burst privateSize next)
local notation3 (prettyPrint := false) "rest" f =>
  (decoder.supported limit burst privateSize next Route Report routed).val.symm f

/-- The same physical construction on the supported team tuple agrees with the
bare source even when its dependent state or ownership table varies with the
returned pins and report guesses. -/
theorem PreparedHistoryDecoder.issuedInputs_supported (Data : Bare → Type*)
    (assembled : ∀ f : Issued, Data ((decode).symm f)) (f : Issued) :
    (⟨forget (rest f),decoder.issuedInputs routed Data assembled (forget (rest f))⟩ : Sigma Data) =
      ⟨(decode).symm f,assembled f⟩ := by
  rw [PreparedHistoryDecoder.supported_bare_symm gen id G pub reg pin L headerWidth code args fixed hw size base fit B routed decoder limit burst privateSize next f]
  exact congrArg (Sigma.mk ((decode).symm f)) (decoder.issuedInputs_symm routed Data assembled f)

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalRoutedIssuedInputs.lean
section

/-! # Native sources on the actual restored broadcast, pins and reports -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (gen : Fragment IO) (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {gen id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "Bare" =>
  ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id))
local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
local notation3 (prettyPrint := false) "decode" => (decoder.bare Route Report routed).val


/-- Original complete tuple from the routed report inverse. In particular the
public bank, register file and final report memory of each team are those of
the actual pinned return. -/
noncomputable def routedBareTuple (f : Issued) : Bare :=
  let i := f.1
  let q := f.2.1
  let v := f.2.2.1
  let claim := f.2.2.2.1
  let rows := f.2.2.2.2
  let source := (routed i q claim).symm ⟨v,rows⟩
  let x := (headers).symm ⟨(⟨code q,source.1,claim⟩ : Fields),source.2.1⟩
  ⟨x,fun u => ⟨(G.jointGuess ib hb sb).symm i u,source.2.2 u⟩⟩

/-- Rewrite the bare decoder inverse to the original physical return even
when the cell directories and their dependent witnesses vary with history. -/
theorem PreparedHistoryDecoder.bare_eq_routed (f : Issued) :
    (decode).symm f = routedBareTuple routed f := by
  rcases f with ⟨i,q,v,claim,reports⟩
  exact PreparedHistoryDecoder.bare_restored gen id G pub reg pin L headerWidth code args fixed hw size base fit B routed decoder i q v claim reports

/-- Read every issued field from the same bare tuple and use the actual
native routed returns as the definitional inverse. -/
noncomputable def PreparedHistoryDecoder.issuedEquiv : Bare ≃ Issued where
  toFun := decode
  invFun := routedBareTuple routed
  left_inv z := (decoder.bare_eq_routed routed ((decode) z)).symm.trans ((decode).symm_apply_apply z)
  right_inv f := (congrArg (decode) (decoder.bare_eq_routed routed f).symm).trans ((decode).apply_symm_apply f)

/-- Assemble native input data on each source tuple, before any team crosses
into a private cell. This covers fields as well as ownership receipts whose
types mention the actual final RAM. -/
noncomputable def PreparedHistoryDecoder.issuedNative (Data : Bare → Sort*)
    (build : ∀ f : Issued, Data (routedBareTuple routed f)) (z : Bare) : Data z :=
  (Equiv.piCongrLeft' Data (decoder.issuedEquiv routed)).symm build z

/-- Reading the recovered tuple returns exactly the physical source payload. -/
theorem PreparedHistoryDecoder.issuedNative_routed (Data : Bare → Sort*)
    (build : ∀ f : Issued, Data (routedBareTuple routed f)) (f : Issued) :
    decoder.issuedNative routed Data build (routedBareTuple routed f) = build f :=
  congrFun ((Equiv.piCongrLeft' Data (decoder.issuedEquiv routed)).apply_symm_apply build) f

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalIssuedObservedFields.lean
section

/-! # The physical header of the restored source tuple -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (gen : Fragment IO) (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {gen id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "Bare" =>
  ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id))
local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
local notation3 (prettyPrint := false) "decode" => (decoder.bare Route Report routed).val


set_option maxRecDepth 6000
set_option maxHeartbeats 1100000

/-- The unfiltered issued header includes its actual raw declaration and all
announced subtotals as well as the padded history. -/
noncomputable def issuedHeader (f : Issued) : Fields :=
  ⟨code f.2.1,((routed f.1 f.2.1 f.2.2.2.1).symm ⟨f.2.2.1,f.2.2.2.2⟩).1,f.2.2.2.1⟩

/-- The native inverse returns exactly the bits of its original header. -/
theorem routedBareTuple.observed (f : Issued) (e : Block (R+1)) :
    JointHeader.observed L (routedBareTuple routed f).1.val e=(issuedHeader routed f).bits := by
  rcases f with ⟨i,q,v,claim,reports⟩
  exact ((routed i q claim).symm ⟨v,reports⟩).2.1.property e

/-- All three header fields of the restored source are the words on the
actual exterior before validating any later private choice. -/
theorem PreparedHistoryDecoder.issued_observed_fields (z : Bare) (p : Fields)
    (seen : ∀ e, JointHeader.observed L z.1.val e=p.bits) :
    p=issuedHeader routed (decoder.issuedEquiv routed z) := by
  let f := decoder.issuedEquiv routed z
  have back : routedBareTuple routed f=z := (decoder.issuedEquiv routed).symm_apply_apply z
  have stored := congrArg (fun x : Bare => JointHeader.observed L x.1.val fixed) back
  exact PositiveFields.bits_injective ((seen fixed).symm.trans (stored.symm.trans (routedBareTuple.observed routed f fixed)))

/-- The original history recovered before the nominal route is the very
history indexing the source, even if the chosen reports are inconsistent. -/
theorem PreparedHistoryDecoder.issued_history_of_profile (z : Bare) (p : Fields) (h : Hist)
    (seen : ∀ e, observed L z.1.val e=p.bits) (encoded : code h=p.profile) :
    (decoder.issuedEquiv routed z).2.1=h := by
  have actual := decoder.issued_observed_fields routed z p seen
  exact code.injective ((congrArg PositiveFields.profile actual).symm.trans encoded.symm)

/-- Recover a source payload indexed by the observed header and its
pre-call geometry history. Its native tuple retains the original banks and
memories, also for a report proposal whose eventual return is empty. -/
noncomputable def PreparedHistoryDecoder.issuedAtProfile (Data : Hist → Fields → Bare → Sort*)
    (build : ∀ f : Issued, Data f.2.1 (issuedHeader routed f) (routedBareTuple routed f))
    (z : Bare) (p : Fields) (h : Hist) (seen : ∀ e, JointHeader.observed L z.1.val e=p.bits)
    (encoded : code h=p.profile) : Data h p z := by
  let E := decoder.issuedEquiv routed
  let witness (a : Bare) := Data (E a).2.1 (issuedHeader routed (E a)) a
  have give (f : Issued) : witness (routedBareTuple routed f) := by
    change Data (E (routedBareTuple routed f)).2.1 (issuedHeader routed (E (routedBareTuple routed f))) _
    rw [show E (routedBareTuple routed f)=f from E.apply_symm_apply f]
    exact build f
  have result : Data (E z).2.1 (issuedHeader routed (E z)) z := decoder.issuedNative routed witness give z
  have profile : (E z).2.1=h := decoder.issued_history_of_profile routed z p h seen encoded
  have fields : p=issuedHeader routed (E z) := decoder.issued_observed_fields routed z p seen
  rw [profile,←fields] at result
  exact result

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenSignedLiteral.lean
section

/-! # Joint installation of the public gate packet and original signed verifier literals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open scoped Classical BigOperators

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally rw pinWidth pc a link ec axes d : ℕ}
    (reader : ChosenReader chart (R+1) r mult tally rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
local notation "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)

variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (valuation entry totals : Fin (R+1) → ℕ) (old : Fin (R+1) → Fin 81 → Word rw)
    (L : Routing.WireLayout (R+1) r link)
    {reserve o field : ℕ} (t : Table (Fin reserve ⊕ Fin 0) o field)
    (boot : Stripe) (bootBits : Fin (R+1) → List Bool) (gap : ℕ)

local notation "tiles" => GridHosts.tileCount axes d
local notation "boxCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "bodyCap" => BottomGridBank.bodyBudget boxCap
local notation "H₀" => headerFactor*logWidth r (k+1)
local notation "dB" => seedDescriptionWidth (k+1) r axes d H₀ bodyCap
local notation3 (prettyPrint := false) "arena" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local notation3 (prettyPrint := false) "fresh" => StartupArena.next arena+gap
local notation3 (prettyPrint := false) "off" => StartupArena.literal arena/4
local notation3 (prettyPrint := false) "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve t.size o field*rw) r
local notation3 (prettyPrint := false) "st" => Allocation.stripe fresh reserve t.size o field off ell
local notation3 (prettyPrint := false) "ext" u => Allocation.fields (old u) fresh reserve t.size o field off ell
local notation3 (prettyPrint := false) "place" => fun u : Fin (R+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (ext u)
local notation3 (prettyPrint := false) "geometryBits" => fun _ : Fin (R+1) =>
  GeometryAdvice.serialized (GeometryAdvice.packet (w:=rw) fresh (Allocation.packed fresh reserve t.size o field rw) t
    (fun i => StartupArena.broadcastBase arena+1+Fin.val i))
local notation3 (prettyPrint := false) "dir" => freeDirectory R r (arena).literal link tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) dB
local notation3 (prettyPrint := false) "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord) sites edges ports
  copies bundles H₀
local notation3 (prettyPrint := false) "data" => reader.startupSitesWith physical P S place fit dir boot st bootBits
  geometryBits strings L.header

/-- One array of literal fields is fixed before the public pin and external wire
assignment. Its gate stripe contains the actual serialized fixed-address table.
The remaining field carries precisely the routed verifier's own private codes. -/
noncomputable def ChosenReader.frozenSignedData : SiteData R r 64 32 rw a := data

/-- A later choice of wire layout with the same broadcast length uses
exactly the same fixed public gate and private verifier literals. -/
theorem ChosenReader.frozenSignedData_header (L' : Routing.WireLayout (R+1) r link) (same : L.header=L'.header) :
    reader.frozenSignedData physical P S fit W pos sites edges ports copies bundles headerFactor valuation entry totals
      old L t boot bootBits gap =
    reader.frozenSignedData physical P S fit W pos sites edges ports copies bundles headerFactor valuation entry totals
      old L' t boot bootBits gap := by
  unfold ChosenReader.frozenSignedData
  rw [same]

/-- The private source used to install the descriptions, with its actual signed
parameter numbers, remains the verifier of the coefficient query after this
specific joint installation. This holds simultaneously for every pin, exterior,
team and scalar specialization, including zero entries. -/
theorem ChosenReader.frozenSignedData_query {F Gadget : Type} [CommRing F]
    (values : Gadget → F) (u : Fin (R+1)) (pin : Fin indexWidth → Bool)
    (wire : Exterior R r link → Bool) :
    let installed := wiringWith physical P data indexWidth link (k+1) ec fit
    (∑ z : W.Hidden pos, (W.seedGrid pos).value
      (fun v b g => interpret values (W.seedTags pos z v b g)) (fun i _ => publicBits installed u pin wire i)) =
    MvPolynomial.map (Int.castRingHom F) (∑ inside : Wires.Edge r 64 rw ec (rw+1) → Bool,
      ∏ i, labelQuery (Fin.last k) (0 : ParseTable.State (Fin (k+1) × Bool) s) (installed.word pin wire inside u i)) := by
  exact WiredWitness.tape_seed_value (D:=D) (q:=axes) (depth:=d) (R:=R) (r:=r) (pins:=indexWidth)
    (link:=link) (k:=k) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1) (a:=tail) (order:=gridOrder)
    (s:=s) (Gadget:=Gadget) (E:=F) physical fit W pos values ((data).enrichedFree physical P (k+1) ec link) u pin wire

local notation3 (prettyPrint := false) "wired" => wiringWith physical P data indexWidth link (k+1) ec fit
local notation3 (prettyPrint := false) "base" => S.withOperands (reader.siteOperandsWith physical P S place fit L.header)
local notation3 (prettyPrint := false) "packets" => fun u : Fin (R+1) => reader.packetAt (place u)
local notation3 (prettyPrint := false) "factors" => W.seedLiteralFactors pos (ParseTable.signedLiteralCode ord) sites edges ports copies bundles

/-- Every completed authenticated route on the installed literal delivers the
original verifier body and its own report-sidecar fields at the actual assigned
receiver, irrespective of later cell checks or scalar values. -/
theorem ChosenReader.frozenSignedData_received (pin : Fin indexWidth → Bool) (wire : Exterior R r link → Bool)
    (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (origin stride : ℕ) (runs : Fin (R+1) → TeamHistory rw)
    (ib hb sb : Fin (R+1) → ℕ) (delivery : ReturnedDelivery wired pin wire L dir pp lp owner origin stride runs
      (fun u => Wiring.pinLayout wired u (ib u) (hb u) (sb u)))
    (room : JointRoom dir (freeStartWith physical r 32 64 rw (k+1)) a boot st)
    (tailPos : 0 < (dir).literal/2) (short : dB ≤ (dir).literal/2)
    (capacity : (bundles*tiles)*dB ≤ (R+1)*r*((dir).literal/2))
    (rep : (k+1+s+2)^24 ≤ r) (hf : 8 ≤ headerFactor) (small : boxCap ≤ k+1) (len : dB ≤ k+1)
    (j : Fin (bundles*tiles)) :
    let c := gridOrder (finProdFinEquiv.symm j).2
    let ps := W.seedPositions pos (ParseTable.signedLiteralCode ord) sites edges ports c
    let slot := origin+(pp j).1*stride+(pp j).2
    let mem := (runs (owner (pp j).1)).history.val.2.2
    (RoutingISA.CellPacket.Chunk.box slot H₀ (CellSparse.Packet.Source.boxBody (factors j))).Stored (fun a => (mem a).val) ∧
      DiagonalTallyBits.WordsAt mem (slot+H₀+bodyCap) (TallySidecar.words H₀ ps) ∧
      (TallySidecar.words H₀ ps).map TapeWord.value = TallySidecar.fields ps := by
  intro c ps slot mem
  have stateFit := seed_states_le (k+1) s r rep
  have hr : 1 ≤ r := (Nat.one_le_pow 24 _ (by omega)).trans rep
  have hg : Fintype.card (Fin (k+1) × Bool) + s + 1 ≤ r := by
    simpa only [ParseTable.State,Fintype.card_fin] using stateFit
  refine W.seedLiteralMatrix_decoded pos (ParseTable.signedLiteralCode ord) sites edges ports copies
    j mem slot hr hg hf small len (ParseTable.signedLiteralCode_bound ord) ?_
  intro bit
  have heard := joint_private_received_with physical P base dir packets boot st bootBits geometryBits strings fit
    pin wire L pp lp owner origin stride runs ib hb sb delivery room rfl tailPos short capacity j bit
  exact (congrArg Fin.val heard).trans (Nat.mod_eq_of_lt ((Bool.toNat_lt _).trans_le
    (Nat.one_lt_pow delivery.word.ne' (by decide : 1 < 2))))

open CellPacketGeometry.History.Native CellSparse.Packet Packing.Inherited Packing.CellAddresses
open Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.BottomReports DiagonalTallyCellReports

variable {siteCap edgeCap portCap cellCount levels keyWidth liveCount gx : ℕ} {Port X O : Type}
    [Fintype Port] [Fintype X] {pw : Port → ℕ}
    (N : Network D Port pw) (cell : N.Site → Fin cellCount) (state : N.Site → Site)
    (sid : N.Site ↪ Fin siteCap) (edgeID : N.Edge ↪ Fin edgeCap) (portID : Port ↪ Fin portCap)
    (F : Fields siteCap edgeCap portCap cellCount levels keyWidth rw X) (x : X → Bool)
    (boxes : Fin siteCap → List (Source.Box O)) (idRow : Fin (bundles*GridHosts.tileCount axes d) → Fin siteCap)
    (host : Fin (bundles*GridHosts.tileCount axes d) → N.Site) (live : Fin liveCount → Port)
    (frame dest sourceBase stride reportGap digits : ℕ) (before placed : ℕ → ℕ)
local notation3 (prettyPrint := false) "pl" => RoutingOutputs.privateLayout frame dest edgeCap cellCount
  (bundles*tiles) dB reportGap
local notation3 (prettyPrint := false) "sourceWord" j => ParseBatchSort.value (fun bit =>
  (SignedFields.frame F boxes idRow sourceBase stride reportGap dB gx digits).eval x (.inr j,bit))

/-- The actual signed pointer operand reaches every original private bit of
this report bundle at its assigned team. Its body and sidecar are authenticated
before, and independently of, all reported use choices. -/
theorem ChosenReader.frozenSignedData_reportReceipt (pin : Fin indexWidth → Bool) (wire : Exterior R r link → Bool)
    (lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (runs : Fin (R+1) → TeamHistory rw) (ib hb sb : Fin (R+1) → ℕ)
    (represented : Represents N cell (fun v => (state v).size) sid edgeID portID F x)
    (codes : ∀ c, (F.cells c).val=c.val)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c<2^rw)
    (hostRows : ∀ j, idRow j = sid (host j))
    (picture : RoutingOutputs.Image F (sid ∘ host) (portID ∘ live) x dest before)
    (placement : (pl).Image before (bundles*tiles) placed) (placeFit : (pl).Fits rw before)
    (delivery : ReturnedDelivery wired pin wire L dir (Directory.ISA.placement placed (pl).raw) lp owner sourceBase stride runs
      (fun u => Wiring.pinLayout wired u (ib u) (hb u) (sb u)))
    (room : JointRoom dir (freeStartWith physical r 32 64 rw (k+1)) a boot st)
    (tailPos : 0 < (dir).literal/2) (short : dB ≤ (dir).literal/2)
    (capacity : (bundles*tiles)*dB ≤ (R+1)*r*((dir).literal/2))
    (j : Fin (bundles*tiles))
    (address : CellPacketGeometry.History.opaquePointer (fun c => sourceBase+c*stride) (fun c => before ((pl).supplied+c))
      ((pl).owner before) reportGap dB j < 2^rw)
    (layout : ReportLayout) (headerWidth : layout.fieldWidth=H₀) (bodyWidth : layout.bodyCap=bodyCap)
    (b : ReportBundle) (siteSlot : b.header.siteSlot = sourceWord j)
    (body : b.factors = factors j)
    (sidecar : b.positions = W.seedPositions pos (ParseTable.signedLiteralCode ord) sites edges ports
      (gridOrder (finProdFinEquiv.symm j).2)) :
    b.delivered layout dB (readings (runs (owner (cell (host j)).val)).history.val.2.2) := by
  intro bit
  rw [siteSlot,body,sidecar,headerWidth,bodyWidth]
  exact chosen_descriptor_bits physical P base dir packets boot st bootBits geometryBits strings fit pin wire L lp
    owner sourceBase stride runs ib hb sb N cell state sid edgeID portID F x represented codes sizeFit boxes idRow
    host hostRows live frame dest reportGap digits before placed picture placement placeFit delivery room rfl
    tailPos short capacity j address bit

section PhysicalBoot

open RoutingISA.Evaluator JointHeader BorderVNP.Cube RoutingISA.CompactMachine

variable (task : Fin (R+1) → SignedTaskArena.Layout) (rawBase teamBase totalBase : Fin (R+1) → ℕ)
    (cubeD cubeN blocks box lanes symbols : ℕ)
local notation3 (prettyPrint := false) "signedOld" u => (task u).extension (rawBase u) (teamBase u) (totalBase u) (old u)
local notation3 (prettyPrint := false) "imageOld" => fun u : Fin (R+1) => CubeHeaderInstall.pinFields (signedOld u)
  (Allocation.stop fresh reserve (Table.size t) o field rw) cubeD (cubeN+1) (lanes*box) blocks reserve
  (Physical.declarationCap cubeN cubeD blocks box lanes symbols)
local notation3 (prettyPrint := false) "overlay₀" v => CubeHeaderInstall.jointFields v fresh reserve (Table.size t) o field
  off ell cubeD cubeN blocks box lanes symbols
local notation3 (prettyPrint := false) "signedExt" => fun u : Fin (R+1) => overlay₀ (signedOld u)
local notation3 (prettyPrint := false) "signedPlaces" => fun u : Fin (R+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (signedExt u)
local notation3 (prettyPrint := false) "signedData" => reader.frozenSignedData physical P S fit W pos sites edges ports copies
  bundles headerFactor valuation entry totals imageOld L t boot bootBits gap
local notation3 (prettyPrint := false) "adOff" => adviceOffsetWith physical r 32 64 rw (k+1)
local notation3 (prettyPrint := false) "first" => freeStartWith physical r 32 64 rw (k+1)

set_option maxHeartbeats 2100000 in
/-- The same installed private W literals, public gate table and signed-task
reader fields serve all the live pins. Every positive exterior on the actual
sewn tape has its native timed boot, full 81-word image and delivered source
fields, before any private preparation or route check. -/
theorem ChosenReader.frozenSignedBoot (fixed : Routing.Block (R+1))
    (regions : JointRoom dir first a boot st) (copyRoom : reader.packetBitCount ≤ r)
    (ceiling : (arena).next < 2^rw) (hw : 0<rw) :
    let T := signedData
    let sewn := SewnTape.wiring (regs:=64) (w:=rw) (ec:=ec) (width:=rw+1) physical fit
      (T.enrichedFree physical P (k+1) ec link) indexWidth
    let packet := fun u : Fin (R+1) => reader.packetAt (signedPlaces u)
    let args := fun u => (arena).unitAddresses adOff (packet u)
    let frame := fun u => sewn.transferFrame u (args u).header (args u).dst
    (∀ u, (args u).Fitted sewn u (packet u) (T.publicWords u) adOff ∧
      packetUnitBudget (args u).advice.count rw (frame u) (sewn.pinLayout u (args u).ibase (args u).hbase (args u).starbase) ≤ T.limit.val) →
    ∀ pin : Fin indexWidth → Bool, ∃ B : (x : {z // PositiveExterior sewn args pin rw z}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver sewn T.publicWords T.registers args pin x.val u,
    ∀ x u, let ad := args u
      let F := sewn.processorFields u pin x.val ad.ibase ad.hbase ad.starbase
      let pub := T.publicWords u
      let hdr := observed L x.val fixed
      let m := (B x u).memory
      (B x u).used ≤ T.limit.val ∧ BootHeaderState F (frame u) ad.advice (packet u) pub hdr (B x u).out m ∧
        JointImage dir first a boot st (bootBits u) (geometryBits u) strings u.val F ∧
        LocalRow.BootPins pub (frame u) (signedExt u) hdr m ∧
        ∀ j : Fin 81, m ((pub 0).val+31+j.val) = (task u).extension (rawBase u) (teamBase u) (totalBase u)
          (overlay₀ (old u)) j := by
  intro T sewn packet args frame ready pin
  obtain ⟨B,ok⟩ := reader.booted_positive_sites physical P S fit valuation entry totals signedExt L dir
    boot st bootBits geometryBits strings SparseExterior.driver fixed pin regions copyRoom ceiling hw ready
  refine ⟨B,?_⟩
  intro x u ad F pub hdr mem
  obtain ⟨cost,loaded,fields⟩ := ok x u
  obtain ⟨cube,taskWords⟩ := reader.signedStartup_boot (task u) arena (valuation u) (entry u) (totals u)
    (rawBase u) (teamBase u) (totalBase u) (old u) fresh reserve (Table.size t) o field off ell cubeD cubeN blocks
    box lanes symbols loaded
  rw [(task u).cube_extension_signed (rawBase u) (teamBase u) (totalBase u) (old u)] at cube
  exact ⟨cost,loaded,fields,cube,taskWords⟩

end PhysicalBoot

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenTaskColumns.lean
section

/-! # The signed mode sum on the calibrated physical task and frozen verifier -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Evaluator RoutingISA.Pins RoutingISA.CompactMachine
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales ResiduePins ResidueIndex ResidueBox TeamSite
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators
set_option maxRecDepth 7000
set_option maxHeartbeats 2400000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally rw pinWidth ec axes d : ℕ} {α ξ : ℝ} {K₀ : Type} [Field K₀]
    (cube : FixedCube K₀) (reader : ChosenReader chart (R+1) r mult tally rw pinWidth)

local notation3 (prettyPrint := false) "eval" => signedBody (cube.cubeID paid)
local notation3 (prettyPrint := false) "P" => (signedProgram (cube.cubeID paid)).program
local notation "lib" => siteLibrary SparseExterior.driver
local notation "marker" => fun _ : Fin 8 => some false
local notation3 (prettyPrint := false) "physical" => cube.signedSiteProgram paid
local notation3 (prettyPrint := false) "freeLen" => freeWidth (cube.signedSiteProgram paid) α 32 64 r rw (k+1)
local notation3 (prettyPrint := false) "ell" => link ξ (R+1) (k+1)

variable (geo : Scale (cube.signedSiteProgram paid) ((withStartup (signedBody (cube.cubeID paid))).slots+1)
    64 32 α ξ r (k+1) R rw ec)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth

variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=TeamScales.link ξ (R+1) (k+1)) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+freeWidth (cube.signedSiteProgram paid) α 32 64 r rw (k+1)))
        (cube.signedSiteProgram paid) geo.fits ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=TeamScales.link ξ (R+1) (k+1)) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+freeWidth (cube.signedSiteProgram paid) α 32 64 r rw (k+1))) (cube.signedSiteProgram paid) geo.fits
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (valuation entry totals : Fin (R+1) → ℕ) (old : Fin (R+1) → Fin 81 → Word rw)
    (L : Routing.WireLayout (R+1) r (TeamScales.link ξ (R+1) (k+1)))
    {reserve o field : ℕ} (sourceTable : Table (Fin reserve ⊕ Fin 0) o field)
    (boot : Stripe) (bootBits : Fin (R+1) → List Bool) (gap : ℕ)

local notation "tiles" => GridHosts.tileCount axes d
local notation "boxCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "bodyCap" => BottomGridBank.bodyBudget boxCap
local notation "H₀" => headerFactor*logWidth r (k+1)
local notation "dB" => seedDescriptionWidth (k+1) r axes d H₀ bodyCap
local notation3 (prettyPrint := false) "arena" => reader.startupArenaWith (n:=k+1) (reg:=64) physical freeLen ell L.header
local notation3 (prettyPrint := false) "fresh" => StartupArena.next arena+gap
local notation3 (prettyPrint := false) "off" => StartupArena.literal arena/4
local notation3 (prettyPrint := false) "stripeW" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve sourceTable.size o field*rw) r
local notation3 (prettyPrint := false) "stripe" => Allocation.stripe fresh reserve sourceTable.size o field off stripeW
local notation3 (prettyPrint := false) "deviceExt" u => Allocation.fields (old u) fresh reserve sourceTable.size o field off stripeW
local notation3 (prettyPrint := false) "place" => fun u : Fin (R+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (deviceExt u)
local notation3 (prettyPrint := false) "geometryBits" => fun _ : Fin (R+1) =>
  GeometryAdvice.serialized (GeometryAdvice.packet (w:=rw) fresh (Allocation.packed fresh reserve sourceTable.size o field rw) sourceTable
    (fun i => StartupArena.broadcastBase arena+1+Fin.val i))
local notation3 (prettyPrint := false) "dir" => freeDirectory R r (arena).literal ell tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) dB
local notation3 (prettyPrint := false) "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord) sites edges ports
  copies bundles H₀
variable (task : SignedTaskArena.Layout) (origin inputs guesses gates : ℕ)
local notation3 (prettyPrint := false) "initial" => cube.signedTaskData paid geo arena task origin inputs guesses gates
local notation3 (prettyPrint := false) "adOff" => adviceOffsetWith physical r 32 64 rw (k+1)
local notation3 (prettyPrint := false) "extension" => fun u : Fin (R+1) => deviceExt u
local notation3 (prettyPrint := false) "packets" => fun u : Fin (R+1) => reader.packetAt (place u)
local notation3 (prettyPrint := false) "live" j => (boxPinCodec (pairedTableParameters (k+1) s) reader.rankFits reader.boxFits).encode j
local notation3 (prettyPrint := false) "mac" => TeamSiteEvents.macros (w:=rw) lib ((k+1)^25+1)

/-- All live columns on the actual calibrated signed-task site. The original
private verifier W and cell-source table are fixed for the full sum. The
frame time, signed branches and failed exterior checks therefore use exactly
the same cutoff and original wires as the eventual wired executions. -/
theorem ChosenReader.frozenTask_columns
    (mode : AllocatedPacketModes eval lib marker geo L.header reader.packetBitCount packets)
    (ok : AllocatedPacketReady eval lib marker geo L.header reader.packetBitCount packets)
    (bad : AllocatedPacketRejects eval lib marker geo L.header reader.packetBitCount packets) :
    let T := reader.frozenSignedData physical P initial geo.fits W pos sites edges ports copies bundles
      headerFactor valuation entry totals old L sourceTable boot bootBits gap
    let sewn := SewnTape.wiring (k:=k) (regs:=64) (w:=rw) (ec:=ec) (width:=rw+1) physical geo.fits
      (T.enrichedFree physical P (k+1) ec ell) indexWidth
    let args := fun u => (arena).unitAddresses adOff (packets u)
    (∀ u, let ad := args u
      ad.Fitted sewn u (packets u) (T.publicWords u) adOff ∧
      packetUnitBudget ad.advice.count rw (sewn.transferFrame u ad.header ad.dst)
        (sewn.pinLayout u ad.ibase ad.hbase ad.starbase) ≤ T.limit.val) ∧
    ∀ j : Index (Fin (Module.finrank (ZMod C.p) chart.E)) (Fin (pairedTableParameters (k+1) s)) (chart.pinRadius (R+1) r),
      signedContraction sewn.slot (live j) = (if (live j)=(live reader.star) then 1 else 0)+
        ∑ ext, ∏ u, positiveMaskedNativeValue sewn eval mac T.publicWords T.registers args (live j)
          T.limit.val T.burst.val ((k+1)^25) ext u ∧
      ∀ ext, ¬ PositiveExterior sewn args (live j) rw ext →
        (∏ u, positiveMaskedNativeValue sewn eval mac T.publicWords T.registers args (live j)
          T.limit.val T.burst.val ((k+1)^25) ext u)=0 := by
  exact reader.jointSiteColumns (k:=k) eval lib marker geo L valuation entry totals extension dir boot stripe bootBits
    geometryBits strings mode ok bad (fun _ => task.ordinary arena origin 0 inputs guesses gates (fun _ => 0))
    (fun _ _ => 0) (fun _ _ => false) (fun _ _ _ => false)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FragmentTaskDirectoryFields.lean
section

/-! # Physical task-frame readback after native emission and stable bucketing -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM SignedTaskArena

variable {w team frame offsets ctl live ports : ℕ} {a : SignedTaskArena.Layout} {f : Layout} {m : Memory w}
    {fit : f.Fits w (readings m)} {cells : a.fragments.cells=f.cells} (e : SparseEmission a f m fit cells)

local notation "old" => readings m
local notation "newMem" => readings e.output
local notation "task" => a.tasks team frame offsets ctl
local notation "R" => a.controlRows team frame offsets ctl live ports

/-- Task-builder frame fields and eight task allocation operands in the
actual native bucket's final RAM. They are the real report/control input
words, outside both the compact fragment arrays and count publication. -/
theorem SparseEmission.task_fields (control : f.control=ctl) (place : a.SparsePlacement frame ctl)
    (outer : (R).Fields old)
    (calls : old (frame+14)=a.before.limit) (tasks : old (frame+89)=(task).tasks)
    (words : ∀ i : Fin 37, old (ctl+i.val)=a.controls i.val) : (task).Fields newMem := by
  have before := place.beforeControl
  have banks := place.beforeBank
  obtain ⟨cellStop,stop,_,_,_,_⟩ := a.sparse_order place.cells
  have fr (i : ℕ) (hi : i < 112) : (newMem) (frame+i) = old (frame+i) :=
    e.original _ (by rw [control]; omega) (.inl (by omega))
  have hdr (i : Fin 8) : (newMem) (ctl+i.val) = a.controls i.val := by
    have n := i.isLt
    exact (e.original _ (by rw [control]; omega) (.inl (by omega))).trans (words ⟨i.val,by omega⟩)
  obtain ⟨id,num,host,ends,nc,_,_,ptr⟩ := outer.frame
  have atZero := fr 0 (by decide)
  simp only [Nat.add_zero] at atZero
  have cZero := hdr ⟨0,by decide⟩
  simp only [Nat.add_zero] at cZero
  constructor
  · exact ⟨atZero.trans id,(fr 7 (by decide)).trans nc,(fr 14 (by decide)).trans calls,
      (fr 15 (by decide)).trans num,(fr 72 (by decide)).trans host,(fr 87 (by decide)).trans ends,
      (fr 89 (by decide)).trans tasks,(fr 92 (by decide)).trans ptr⟩
  · exact ⟨cZero,hdr 1,hdr 2,hdr 3,hdr 4,hdr 5,hdr 6,hdr 7⟩

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end
