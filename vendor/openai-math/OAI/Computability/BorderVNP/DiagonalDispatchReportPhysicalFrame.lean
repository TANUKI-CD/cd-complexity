-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalSignedDemandPacket
import OAI.Computability.BorderVNP.CubeLabelNetworkRun
import OAI.Computability.BorderVNP.PackedNativeDemandRows
import OAI.Computability.BorderVNP.CubeScatterReturnedPadding
import OAI.Computability.BorderVNP.CubeRouteCalibratedTable
import OAI.Computability.BorderVNP.CubeRouteScheduledGuard
import OAI.Computability.BorderVNP.DiagonalSignedControlWordRoom
import OAI.Computability.BorderVNP.PackedNativeDemandIntervals
import OAI.Computability.BorderVNP.DiagonalRoutedOriginalOwnerWords
import OAI.Computability.BorderVNP.FiniteEvaluatorSignedPublicEntries
import OAI.Computability.BorderVNP.DiagonalCanonicalCandidateReplay
import OAI.Computability.BorderVNP.DiagonalReturnedWriterReportFrame
import OAI.Computability.BorderVNP.DiagonalOwnedReportReconstruction
import OAI.Computability.BorderVNP.CubeRouteCompletedPreparation
import OAI.Computability.BorderVNP.DiagonalIssuedArgumentInitialization
import OAI.Computability.BorderVNP.DiagonalCandidateReturnedScan
import OAI.Computability.BorderVNP.DiagonalCalendarPlannerTask
import OAI.Computability.BorderVNP.DiagonalObservedDispatchReportRows

set_option Elab.async true

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/PackedNativeDemandImage.lean
section

/-! # The geometry invocation installs the fixed signed packet's balancing inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing Shortening CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA VPVNP.BurstRAM
open BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

variable {D s n d k w : ℕ} {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}

/-- The actual placement and publication leave the chooser reading the
fixed history's exact incoming rows, physical cell numbers and sparse cable IDs. -/
theorem published_placement {W : ℕ} (l : LabelIndex.Layout) (N : Network D P bits)
    (cell : N.Site → Fin l.cells) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (edgeID : N.Edge ↪ Fin l.cableCount) (portID : P ↪ Fin n)
    (F : Fields s l.cableCount n l.cells d k w σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (hk : k ≤ w) (wFit : w ≤ W) (cells : 0 < l.cells)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (width : ∀ p, bits (live p) = dir.block) (bounds : dir.DestinationBounds)
    (head gap : ℕ) (before : ℕ → ℕ) (mid : Memory W) :
    let q := privateLayout head l.cables l.cableCount l.cells dir.entries dir.description gap
    let list := rows N cell edgeID portID dir old live gap
    let recv := receiver N cell edgeID portID dir old live gap bounds
    let mem := readings (Directory.ISA.publish mid head l.deliveries list)
    Image F (siteID ∘ old) (portID ∘ live ∘ finProdFinEquiv.symm) x l.cables before →
    q.Image before dir.entries (readings mid) → q.Fits W before →
    list.length = l.deliveryCount → head+9 < l.cables → head+9 < l.deliveries →
    (l.cables+l.cableCount*3 ≤ l.deliveries ∨ l.deliveries+7*l.deliveryCount ≤ l.cables) →
    (∀ i : Fin list.length, ∀ b ∈ list[i.val].words, b < 2^W) →
    ∃ (ep : Endpoints l mem) (dataOrd : Fin list.length ≃ Fin l.deliveryCount),
      RowPlacement (networkRows N cell recv (fun i => list[i.val].width)) (fromTables l mem ep)
        (Equiv.refl _) ((CableTriples.wireOrd N cell edgeID).sumMap dataOrd.toEmbedding) := by
  intro q list recv mem img run room count first second clear rawFit
  let ptr := bases l.cables l.cableCount l.cells dir.entries
  let published := dir.directory (Directory.ISA.placement (readings mid) ptr.privatePairs)
    (Directory.ISA.placement (readings mid) ptr.livePairs)
  have eq : list = published := rows_eq_native N cell edgeID portID dir old live gap aux siteID F x head l.cables
    before (readings mid) net code fit bounds width img run room
  let wordsFit (rs : List Directory.Row) := ∀ i : Fin rs.length, ∀ b ∈ rs[i.val].words, b < 2^W
  let image (rs : List Directory.Row) := ∃ r : Fin rs.length → Fin l.cells, (∀ i, (r i).val = rs[i.val].cell) ∧
    ∃ (ep : Endpoints l (readings (Directory.ISA.publish mid head l.deliveries rs)))
      (dataOrd : Fin rs.length ≃ Fin l.deliveryCount), RowPlacement (networkRows N cell r (fun i => rs[i.val].width))
        (fromTables l _ ep) (Equiv.refl _) ((CableTriples.wireOrd N cell edgeID).sumMap dataOrd.toEmbedding)
  have result : image published := after_private_placement l N cell aux siteID edgeID portID F x net code fit hk wFit cells
    dir old live width bounds head gap before mid img run room ((congrArg List.length eq).symm.trans count)
    first second clear ((congrArg wordsFit eq).mp rawFit)
  obtain ⟨r,atRow,ep,ord,models⟩ := (congrArg image eq).mpr result
  have same : r = recv := funext fun i => Fin.ext ((atRow i).trans (receiver_val N cell edgeID portID dir old live gap bounds i).symm)
  exact ⟨ep,ord,same ▸ models⟩


section Chooser

open Diagonal Diagonal.CellEntries

variable {ne np r : ℕ} {K Team : Type} [Field K]
    (l : LabelIndex.Layout) (N : Network D P bits) (cell : N.Site → Fin l.cells)
    (edge : N.Edge ↪ Fin l.cableCount) (port : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (gap : ℕ) (bounds : dir.DestinationBounds) (cube : FixedCube K) (team : Fin (r+1) ≃ Team)
    {d : ℕ} (hd : 0 < d) {volume : ℝ} {cap : ℕ}
local_atom "list" => rows N cell edge port dir old live gap
local_atom "widths" => fun i : Fin (list).length => (list)[i.val].width
local_atom "recv" => receiver N cell edge port dir old live gap bounds

/-- Any chooser pass on the true published row image writes exactly the label
of the fixed signed packet at each physical cell address. -/
theorem packet_label_stored (budget : PackedLabelBudget N cell recv widths volume cap (d^(cube.pred+1)))
    {before : ℕ → ℕ} (ep : Endpoints l before) {dataOrd : Fin (list).length ≃ Fin l.deliveryCount}
    (placed : RowPlacement (networkRows N cell recv widths) (fromTables l before ep) (Equiv.refl _)
      ((CableTriples.wireOrd N cell edge).sumMap dataOrd.toEmbedding))
    {w : ℕ} (mem : Memory w) (lab : ℕ)
    (written : ∀ c : Fin l.cells, (mem (lab+c.val)).val = (tableCodes l before ep (d^(cube.pred+1)-1) c).val)
    (c : Fin l.cells) :
    memoryLabel mem lab (Equiv.refl _) cube.pred d hd c =
      (packet N cell edge port dir old live gap bounds cube team hd budget).label c := by
  have read := decoded_tableCodes N cell recv widths l before ep (Equiv.refl _) placed cube.pred d hd c
  have code : Fin.ofNat (d^(cube.pred+1)-1+1) (mem (lab+c.val)).val =
      tableCodes l before ep (d^(cube.pred+1)-1) c := by
    apply Fin.ext
    rw [Fin.val_ofNat,written,Nat.mod_eq_of_lt (Fin.isLt _)]
  change decodeProduct cube.pred d hd _ = meanPackedLabel N cell recv widths (List.finRange l.cells) cube.pred d hd c
  rw [show Fin.ofNat (d^(cube.pred+1)-1+1) (mem (lab+((Equiv.refl (Fin l.cells)) c).val)).val =
    tableCodes l before ep (d^(cube.pred+1)-1) c from code]
  simpa using read

end Chooser
end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedPublishedMeanRows.lean
section

/-! # The public traffic rows of the signed network after actual directory publication -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP BurstRAM TeamContraction ProcessorSlots PackedHistoryCircuit Packing RoutingOutputs Crossing
open CellAddresses CellAddressCircuit CellAddressPhysical Packing.Directory BorderVNP.Cube
open Cube.Physical Cube.MeanChoice Cube.LabelIndex
open private transfer_rows from OAI.Computability.BorderVNP.CubeScatterReturnedPadding
open scoped Classical

variable {D s n d k b w : ℕ} {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (a : CubeArena.Layout) (dir : Directory.Layout) (N : Network D P bits) (cell : N.Site → Fin a.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin a.cables) (portID : P ↪ Fin n)
    (F : Fields s a.cables n a.cells d k b σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (wordFit : b ≤ w) (positive : 0<a.cells)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ j,bits (live j)=dir.block) (bounds : dir.DestinationBounds)
    (pub : Arg → Word w) (base origin gap : ℕ) (before mid : Memory w)

local_atom "head" => (pub 0).val
local_atom "pr" => privateLayout head origin a.cables a.cells dir.entries dir.description gap
local_atom "tables" => bases origin a.cables a.cells dir.entries
local_atom "pp" => ISA.placement (readings mid) (pr).raw
local_atom "lp" => ISA.placement (readings mid) (tables).livePairs
local_atom "rows" => dir.directory pp lp
local_atom "published" => readings (ISA.publish mid head base rows)
local_atom "geometry" => LabelIndex.layout head published
local_atom "list" => NativeDemands.rows N cell edgeID portID dir original live gap
local_atom "recv" => NativeDemands.receiver N cell edgeID portID dir original live gap bounds

include net ids wireFit hk wordFit positive liveWidth in
set_option maxHeartbeats 850000 in
/-- The real returned private-placement RAM determines every label input. Its
data receiver and width are the original signed demand row's receiver and
width, independently of the chosen physical exterior. The sparse IDs and the
canonical numerical cell enumeration address the hardware directory itself. -/
theorem signed_published_mean_rows {I : Type} [Fintype I] {sc : I → Fin a.cells} {sid : I ↪ ℕ} {sw : I → ℕ} {pins}
    (write : SlottedWriter a dir pp lp pins pub mid base sc sid sw)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings before))
    (placed : (pr).Image (readings before) dir.entries (readings mid)) (fit : (pr).Fits w (readings before))
    (hdr : Header head origin a.cables a.cells dir.entries (readings before))
    (scratch : base+7*dir.candidates ≤ origin) (originFits : origin<2^w)
    (teams : dir.teams≤2^w) (procs : dir.processors≤2^w) (fields : dir.fields≤2^w) (literal : dir.literal<2^w)
    (cells : a.cells≤2^w) (stride : a.cellStride≤2^w) :
    list = rows ∧ ∃ (count : (geometry).cells=a.cells) (ep : Endpoints geometry published)
      (edges : N.CrossingEdge cell ↪ Fin (geometry).cableCount) (data : Fin (list).length ≃ Fin (geometry).deliveryCount),
      RowPlacement (networkRows N cell recv (fun i : Fin (list).length => list[i.val].width))
        (fromTables geometry published ep) (finCongr count.symm) (edges.sumMap data.toEmbedding) := by
  have same := NativeDemands.rows_eq_native N cell edgeID portID dir original live gap aux siteID F x
    head origin (readings before) (readings mid) net ids wireFit bounds liveWidth img placed fit
  have chosen := FiniteDiagonal.slotted_label_placement a dir N cell aux siteID edgeID portID F x net ids wireFit
    hk wordFit positive original live liveWidth pub base origin gap before mid write img placed fit hdr scratch
    originFits teams procs fields literal cells stride
  obtain ⟨count,ep,edges,data,receiver,cellID,network⟩ := chosen
  exact ⟨same,count,ep,transfer_rows N cell list rows same recv
    (NativeDemands.receiver_val N cell edgeID portID dir original live gap bounds) geometry published count ep
    ⟨count,ep,edges,data,receiver,cellID,network⟩⟩

include net ids wireFit hk wordFit positive liveWidth in
set_option maxHeartbeats 950000 in
/-- The common input rows retain the particular occupied cable slot used
by the original signed packet at each crossing.
All four directory pointers/counts are read from the actual published RAM. -/
theorem signed_published_cable_rows {I : Type} [Fintype I] {sc : I → Fin a.cells} {sid : I ↪ ℕ} {sw : I → ℕ} {pins}
    (write : SlottedWriter a dir pp lp pins pub mid base sc sid sw)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings before))
    (placed : (pr).Image (readings before) dir.entries (readings mid)) (fit : (pr).Fits w (readings before))
    (hdr : Header head origin a.cables a.cells dir.entries (readings before))
    (scratch : base+7*dir.candidates ≤ origin) (originFits : origin<2^w)
    (teams : dir.teams≤2^w) (procs : dir.processors≤2^w) (fields : dir.fields≤2^w) (literal : dir.literal<2^w)
    (cells : a.cells≤2^w) (stride : a.cellStride≤2^w) :
    (geometry).cables=origin ∧ (geometry).cableCount=a.cables ∧ (geometry).deliveries=base ∧
      (geometry).deliveryCount=(list).length ∧ ∃ (count : (geometry).cells=a.cells)
        (ep : Endpoints geometry published) (edges : N.CrossingEdge cell ↪ Fin (geometry).cableCount)
        (data : Fin (list).length ≃ Fin (geometry).deliveryCount),
        (∀ e, (edges e).val=(edgeID e.val).val) ∧
        RowPlacement (networkRows N cell recv (fun i : Fin (list).length => list[i.val].width))
          (fromTables geometry published ep) (finCongr count.symm) (edges.sumMap data.toEmbedding) := by
  have same := NativeDemands.rows_eq_native N cell edgeID portID dir original live gap aux siteID F x
    head origin (readings before) (readings mid) net ids wireFit bounds liveWidth img placed fit
  have num : (rows).length ≤ dir.candidates := dir.directory_length_le pp lp
  have low : head+112 ≤ base := write.rawStart
  have early : head+11<origin := by omega
  have src : readings before (head+8)=base :=
    (private_before_ends placed _ (by dsimp [bases]; omega)).symm.trans write.pointers.1
  obtain ⟨ca,cc,de,rc,cn⟩ := chooser_header (readings before) mid rows hdr src early (by omega) placed (by omega)
  change (geometry).cables=origin at ca
  change (geometry).cableCount=a.cables at cc
  change (geometry).deliveries=base at de
  change (geometry).deliveryCount=(rows).length at rc
  change (geometry).cells=a.cells at cn
  let named : LabelIndex.Layout :=
    {geometry with cables:=origin,cableCount:=a.cables,deliveries:=base,deliveryCount:=(list).length,cells:=a.cells}
  have dataCount := rc.trans (congrArg List.length same.symm)
  have unchanged (l : LabelIndex.Layout) (v e u t c : ℕ) (h₁ : v=l.cables) (h₂ : e=l.cableCount)
      (h₃ : u=l.deliveries) (h₄ : t=l.deliveryCount) (h₅ : c=l.cells) :
      {l with cables:=v,cableCount:=e,deliveries:=u,deliveryCount:=t,cells:=c}=l := by
    subst_vars
    rfl
  have numbered : named=geometry := unchanged _ _ _ _ _ _ ca.symm cc.symm de.symm dataCount.symm cn.symm
  have shortRows : base+7*(list).length ≤ origin :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left 7 ((congrArg List.length same).le.trans num)) base).trans scratch
  let wordsFit (rs : List Directory.Row) := ∀ i : Fin rs.length,∀ j ∈ rs[i.val].words,j<2^w
  have rawFits : wordsFit list := (congrArg wordsFit same).mpr
    (FiniteDiagonal.slotted_row_words write teams procs fields literal cells stride)
  obtain ⟨ep,data,model⟩ := NativeDemands.published_placement named N cell aux siteID edgeID portID F x net ids
    wireFit hk wordFit positive dir original live liveWidth bounds head gap (readings before) mid img placed fit
    rfl (by change head+9<origin; omega) (by change head+9<base; omega)
    (Or.inr shortRows) rawFits
  let image (names : LabelIndex.Layout) (rs : List Directory.Row) :=
    ∃ (count : names.cells=a.cells) (ep : Endpoints names (readings (ISA.publish mid head base rs)))
      (edges : N.CrossingEdge cell ↪ Fin names.cableCount) (data : Fin (list).length ≃ Fin names.deliveryCount),
      (∀ e, (edges e).val=(edgeID e.val).val) ∧
        RowPlacement (networkRows N cell recv (fun i : Fin (list).length => list[i.val].width))
          (fromTables names _ ep) (finCongr count.symm) (edges.sumMap data.toEmbedding)
  have fixed : image named list := ⟨rfl,ep,CableTriples.wireOrd N cell edgeID,data,fun _ => rfl,model⟩
  exact ⟨ca,cc,de,dataCount,(congrArg₂ image numbered same).mp fixed⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedChooserLayout.lean
section

/-! # A common physical interval layout on all native returns of the signed history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing BorderVNP.Cube Cube.Physical Cube.NativeIntervals LocalRow CubeArena CubeHeaderInstall
open TeamContraction.JointHeader VPVNP.BurstRAM

/-- The single absolute interval directory for the selected sparse cable slots. -/
def signedChooserLayout (a : CubeArena.Layout) (frame origin : ℕ) : Cube.NativeIntervals.Layout :=
  ⟨frame,origin,a.cables,a.publicBase,a.alphabet,a.widthBase,a.ordinalBase⟩

variable {w R X : ℕ} {a : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {slotted : Memory w} {base : ℕ} {pub : Arg → Word w} {f : BroadcastFrame} {old : Fin 81 → Word w}
    {fresh gates outputs width off ell controls : ℕ} {G : List Bool} {claims : List (List Bool)}
    {pad : ℕ} {raw : Broadcast a.n a.header.d a.header.cap}
    (room : PinnedRawInput (ar := a) (D := D) (pp := pp) (lp := lp) (pub := pub) (slotted := slotted) (base := base)
      f old fresh gates outputs width off ell controls G claims pad raw R X)
include room

local_atom "head" => (pub 0).val
local_atom "image" => readings (Packing.Directory.ISA.publish slotted head base (D.directory pp lp))
local_atom "t" => LabelIndex.layout head image

/-- Control words 48, 56, 57 and 58, together with the two occupied cable
fields published by the signed directory writer, give exactly the same
interval layout at every calling team. -/
theorem PinnedRawInput.signed_chooser_layout (origin : ℕ) (start : (t).cables=origin) (count : (t).cableCount=a.cables) :
    NativeIntervals.chooserLayout t head (image (head+48)) (image (head+57)) (image (head+58)) =
      signedChooserLayout a head origin := by
  have bound := room.arena
  have pos : 0<a.header.d := (Nat.succ_pos 1).trans_le room.alphabet
  have square : a.alphabet ≤ a.alphabet^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (pow_pos pos _)
  obtain ⟨_,_,_,_,_,_,_,_⟩ := a.writer_order
  obtain ⟨_,_,_,_,_⟩ := arena_label_arrays a
  have growth : a.powerBase+a.n+1=a.groupWeights := by simp only [Layout.groupWeights,Nat.add_assoc]
  have prior : a.ordinalBase≤a.powerBase := by
    dsimp only [Layout.powerBase]
    omega
  have f48 := room.boot.arenaOperand a old fresh G.length gates outputs width off ell
    (k := 48) (value := a.publicBase) rfl (by omega)
  have f56 := room.boot.arenaOperand a old fresh G.length gates outputs width off ell
    (k := 56) (value := a.alphabet) rfl (by omega)
  have f57 := room.boot.arenaOperand a old fresh G.length gates outputs width off ell
    (k := 57) (value := a.widthBase) rfl (by omega)
  have f58 := room.boot.arenaOperand a old fresh G.length gates outputs width off ell
    (k := 58) (value := a.ordinalBase) rfl (by omega)
  change image (head+48)=a.publicBase at f48
  change (t).labels=a.alphabet at f56
  change image (head+57)=a.widthBase at f57
  change image (head+58)=a.ordinalBase at f58
  unfold NativeIntervals.chooserLayout signedChooserLayout
  rw [start,count,f48,f56,f57,f58]

/-- The genuine joint header also contains the pair directory and the two
static row widths read by the cable-host writer. -/
theorem PinnedRawInput.signed_host_operands :
    image (head+91)=a.pairDirectory ∧ image (head+93)=Tally.bankWidth a.n a.b a.h a.K a.s ∧
      image (head+94)=Tally.selectorWidth a.n a.K a.h := by
  have fit := room.arena
  have symbols := room.alphabet
  have base : 0<a.header.d*a.header.d := Nat.mul_pos (by omega) (by omega)
  have times : 0<(a.header.d*a.header.d)^(a.n+1)*2*a.header.blocks := by
    have positive := room.blocks
    positivity
  have words := Nat.le_mul_of_pos_left (Tally.bankWidth a.n a.b a.h a.K a.s) times
  have high : a.header.packetBase+(a.header.d*a.header.d)^(a.n+1)*2*a.header.blocks*Tally.bankWidth a.n a.b a.h a.K a.s ≤ a.publicBase := by
    dsimp only [Layout.publicBase,Layout.vertexBase,Layout.singleBank,Layout.packetEnd,bankStop]
    omega
  obtain ⟨_,_,_,_,_,_,_,_⟩ := a.writer_order
  have select := selector_room a.n a.b a.h a.K a.s
  exact ⟨room.boot.arenaOperand a old fresh G.length gates outputs width off ell
      (k := 91) (value := a.pairDirectory) rfl (by omega),
    room.boot.arenaOperand a old fresh G.length gates outputs width off ell
      (k := 93) (value := Tally.bankWidth a.n a.b a.h a.K a.s) rfl (by omega),
    room.boot.arenaOperand a old fresh G.length gates outputs width off ell
      (k := 94) (value := Tally.selectorWidth a.n a.K a.h) rfl (by omega)⟩

/-- The published geometry begins at the real allocation destination.
Every initial triple fitting the emitted word count precedes the next cube header. -/
theorem PinnedRawInput.signed_cable_extent (occupied : 3*a.cables≤outputs) :
    GeometryAdvice.Allocation.dest fresh G.length gates outputs width+3*a.cables≤a.header.header := by
  have header := congrArg CubeHeaderInstall.Inputs.header room.geometry
  change a.header.header=GeometryAdvice.Allocation.stop fresh G.length gates outputs width w at header
  rw [header]
  change _≤GeometryAdvice.Allocation.dest fresh G.length gates outputs width+outputs+_+_
  omega

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedPublishedIntervalRows.lean
section

/-! # Intervals on the actual signed cable addresses after the native chooser -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP BurstRAM TeamContraction ProcessorSlots PackedHistoryCircuit Packing RoutingOutputs Crossing
open CellAddresses CellAddressCircuit CellAddressPhysical Packing.Directory BorderVNP.Cube
open Cube.Physical Cube.MeanChoice Cube.LabelIndex
open Cube.NativeIntervals Cube.HostScatter TeamContraction.JointHeader LocalRow CubeHeaderInstall
open scoped Classical

variable {D s n d k b w : ℕ} {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (a : CubeArena.Layout) (dir : Directory.Layout) (N : Network D P bits) (cell : N.Site → Fin a.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin a.cables) (portID : P ↪ Fin n)
    (F : Fields s a.cables n a.cells d k b σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (wordFit : b ≤ w) (positive : 0<a.cells)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ j,bits (live j)=dir.block) (bounds : dir.DestinationBounds)
    (pub : Arg → Word w) (base origin gap : ℕ) (before mid : Memory w)

local_atom "head" => (pub 0).val
local_atom "pr" => privateLayout head origin a.cables a.cells dir.entries dir.description gap
local_atom "tables" => bases origin a.cables a.cells dir.entries
local_atom "rawPlace" => ISA.placement (readings mid) (pr).raw
local_atom "livePlace" => ISA.placement (readings mid) (tables).livePairs
local_atom "rows" => dir.directory rawPlace livePlace
local_atom "published" => readings (ISA.publish mid head base rows)
local_atom "geometry" => LabelIndex.layout head published
local_atom "list" => NativeDemands.rows N cell edgeID portID dir original live gap
local_atom "recv" => NativeDemands.receiver N cell edgeID portID dir original live gap bounds

local_atom "il" => signedChooserLayout a head origin
local_atom "sizes" => (fun i : Fin (list).length => list[i.val].width)

include net ids wireFit hk wordFit positive liveWidth in
set_option maxHeartbeats 1200000 in
/-- An actual signed chooser and interval return yields the signed history's
fixed cable order, its true mean label and the common interval geometry.
The original post-chooser RAM is retained for subsequent owned reads. -/
theorem signed_published_interval_rows {I : Type} [Fintype I] {sc : I → Fin a.cells} {sid : I ↪ ℕ} {sw : I → ℕ} {pins}
    (write : SlottedWriter a dir rawPlace livePlace pins pub mid base sc sid sw)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings before))
    (placed : (pr).Image (readings before) dir.entries (readings mid)) (fit : (pr).Fits w (readings before))
    (hdr : Header head origin a.cables a.cells dir.entries (readings before))
    (scratch : base+7*dir.candidates ≤ origin) (originFits : origin<2^w)
    (teams : dir.teams≤2^w) (procs : dir.processors≤2^w) (fields : dir.fields≤2^w) (literal : dir.literal<2^w)
    (cells : a.cells≤2^w) (stride : a.cellStride≤2^w)
    {f : BroadcastFrame} {old : Fin 81 → Word w} {fresh gates outputs width off ell controls R X : ℕ}
    {G : List Bool} {claims : List (List Bool)} {pad : ℕ} {raw : Broadcast a.n a.header.d a.header.cap}
    (room : PinnedRawInput (ar := a) (D := dir) (pp := rawPlace) (lp := livePlace) (pub := pub) (slotted := mid) (base := base)
      f old fresh gates outputs width off ell controls G claims pad raw R X)
    (below : origin+3*a.cables≤a.header.header)
    {mac : TeamOpcode.Macros w 8} {r z : Bank w} {tr : List (TeamRAM.Event w)} {endMem : Memory w}
    (run : Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) r (ISA.publish mid head base rows) tr z endMem) :
    let alphabet : 0<a.header.d := by have := room.alphabet; omega
    let labels := meanPackedLabel N cell recv sizes (List.finRange a.cells) a.n a.header.d alphabet
    ∃ memory : Memory w, (il).Image (readings memory) (il).count (readings endMem) ∧
      (il).Fits w (readings memory) ∧ (il).Fields (readings memory) ∧ CableColumns a head il (readings memory) ∧
      (∀ x<a.publicBase, readings endMem x=published x) ∧
      ∃ row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin a.cables,
        (∀ e, row (NativeDemands.cableOrder N cell edgeID e)=edgeID e.val) ∧
        PhysicalRows N cell il (readings memory) (NativeDemands.cableOrder N cell edgeID) row
          Fin.valEmbedding labels (productCode a.n a.header.d a.alphabet rfl) := by
  intro alphabet labels
  obtain ⟨cables,slots,deliveries,number,count,ep,edges,data,aligned,model⟩ :=
    signed_published_cable_rows a dir N cell aux siteID edgeID portID F x net ids wireFit hk wordFit positive
      original live liveWidth bounds pub base origin gap before mid write img placed fit hdr scratch originFits
      teams procs fields literal cells stride
  let loc := chooserLayout geometry head (published (head+48)) (published (head+57)) (published (head+58))
  have fixed : loc=il := room.signed_chooser_layout origin cables slots
  have labs : loc.labels=a.publicBase := congrArg NativeIntervals.Layout.labels fixed
  have offsets : loc.ordinals=a.ordinalBase := congrArg NativeIntervals.Layout.ordinals fixed
  have letters : a.header.d^(a.n+1)=(geometry).labels := (congrArg NativeIntervals.Layout.alphabet fixed).symm
  have rowsEq := NativeDemands.rows_eq_native N cell edgeID portID dir original live gap aux siteID F x
    head origin (readings before) (readings mid) net ids wireFit bounds liveWidth img placed fit
  have dataEnd : (geometry).deliveries+(geometry).deliveryCount*7≤loc.labels := by
    rw [deliveries,number,rowsEq,labs]
    have lower := a.writer_order.1
    exact write.rawEnd.trans (by omega)
  obtain ⟨memory,image,fits,headers,space,low,ord,row,rowEdges,physical⟩ :=
    HostScatter.chooser_columns (ar := a) N cell recv sizes room.labels run (finCongr count.symm) edges data.toEmbedding
      alphabet letters model dataEnd (by rw [cables]; exact write.rawStart.trans (by omega))
      (by rwa [cables,slots]) count slots.le labs offsets
  have ascending {m n : ℕ} (h : m=n) : (List.finRange n).map (finCongr h).symm=List.finRange m := by
    subst n
    simp
  have codes {m n : ℕ} (h : m=n) : (finCongr h).toEmbedding.trans Fin.valEmbedding=Fin.valEmbedding := by
    subst n
    rfl
  rw [ascending count.symm,codes count.symm] at physical
  let columns (l : NativeIntervals.Layout) := ∃ mem : Memory w, l.Image (readings mem) l.count (readings endMem) ∧
    l.Fits w (readings mem) ∧ l.Fields (readings mem) ∧ CableColumns a head l (readings mem) ∧
    (∀ x<a.publicBase, readings endMem x=published x) ∧
    ∃ (order : N.CrossingEdge cell ≃ Fin (Fintype.card (N.CrossingEdge cell)))
      (table : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin l.count),
      (∀ e,(table (order e)).val=(edgeID e.val).val) ∧ ∀ h : a.header.d^(a.n+1)=l.alphabet,
        PhysicalRows N cell l (readings mem) order table Fin.valEmbedding labels (productCode a.n a.header.d l.alphabet h)
  have actual : columns loc := ⟨memory,image,fits,headers,space,low,ord,row,
    fun e => (congrArg Fin.val (rowEdges e)).trans (aligned e), fun _ => physical⟩
  obtain ⟨mem,img,fit,hdr,room',low',order,table,slots,rows'⟩ := (congrArg columns fixed).mp actual
  have exactRows : ∀ e, table (order e)=edgeID e.val := fun e => Fin.ext (slots e)
  obtain rfl := (NativeDemands.cableOrder_eq_of_aligned N cell edgeID order table exactRows).symm
  exact ⟨mem,img,fit,hdr,room',low',table,exactRows,rows' rfl⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedPublishedHostPointers.lean
section

/-! # Signed host pointers in the reached directory publication -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing BorderVNP.Cube Cube.Physical Cube.NativeIntervals LocalRow CubeArena CubeHeaderInstall
open TeamContraction.JointHeader VPVNP.BurstRAM FiniteEvaluator

variable {w R X : ℕ} {a : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {slotted : Memory w} {base : ℕ} {pub : Arg → Word w} {f : BroadcastFrame} {old : Fin 81 → Word w}
    {fresh gates outputs width off ell controls : ℕ} {G : List Bool} {claims : List (List Bool)}
    {pad : ℕ} {raw : Broadcast a.n a.header.d a.header.cap}
    (room : PinnedRawInput (ar := a) (D := D) (pp := pp) (lp := lp) (pub := pub) (slotted := slotted) (base := base)
      f old fresh gates outputs width off ell controls G claims pad raw R X)
include room

/-- All eight host operands in the reached signed RAM have their physical
addresses and native row widths. The bound for each bank comes from the
allocated arena and the signed packet widths in this same publication. -/
theorem PinnedRawInput.signed_host_pointers :
    CubeAllocation.HostPointers a (pub 0).val
      (readings (Packing.Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp))) := by
  intro k member value field
  have fits := room.arena
  obtain ⟨_,labels,group,pair,host,records,reserved,endRoom⟩ := a.writer_order
  have ordPower : a.ordinalBase+a.cables=a.powerBase := rfl
  have powerGroup := a.group_order.2.2.2.2.2.2.2.1
  have alpha : a.dataMean+a.alphabet=a.widthBase := rfl
  have widthOrd : a.widthBase≤a.ordinalBase := Nat.le_add_right ..
  have single := a.separated.2.1
  have vertex : a.vertexBase ≤ a.publicBase := Nat.le_add_right ..
  obtain ⟨dirWord,bankWord,selectorWord⟩ := room.signed_host_operands
  simp only [CubeAllocation.hostPointerFields,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [CubeArena.Layout.operand,Option.some.injEq] at field <;> subst value
  all_goals first | exact dirWord | exact bankWord | exact selectorWord |
    exact room.boot.arenaOperand a old fresh G.length gates outputs width off ell rfl (by omega)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedPublishedWeightImage.lean
section

/-! # Actual group weights of the published signed network and canonical packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP BurstRAM TeamContraction ProcessorSlots PackedHistoryCircuit Packing RoutingOutputs Crossing
open CellAddresses CellAddressCircuit CellAddressPhysical Packing.Directory BorderVNP.Cube
open Cube.Physical Cube.MeanChoice Cube.LabelIndex
open TeamContraction.JointHeader CubeHeaderInstall LocalRow CubeArena Tally Physical.NativeAssignments
open private canonicalRead from OAI.Computability.BorderVNP.RoutingISAScheduleClockRawRows
open private actualMinimum from OAI.Computability.BorderVNP.CubeRouteCalibratedTable
open scoped Classical

variable {D s n d k b w : ℕ} {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (a : CubeArena.Layout) (dir : Directory.Layout) (N : Network D P bits) (cell : N.Site → Fin a.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin a.cables) (portID : P ↪ Fin n)
    (F : Fields s a.cables n a.cells d k b σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (wordFit : b ≤ w) (positive : 0<a.cells)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ j,bits (live j)=dir.block) (bounds : dir.DestinationBounds)
    (pub : Arg → Word w) (base origin gap : ℕ) (before mid : Memory w)

local_atom "head" => (pub 0).val
local_atom "pr" => privateLayout head origin a.cables a.cells dir.entries dir.description gap
local_atom "tables" => bases origin a.cables a.cells dir.entries
local_atom "pp" => ISA.placement (readings mid) (pr).raw
local_atom "lp" => ISA.placement (readings mid) (tables).livePairs
local_atom "rows" => dir.directory pp lp
local_atom "published" => readings (ISA.publish mid head base rows)
local_atom "geometry" => LabelIndex.layout head published
local_atom "list" => NativeDemands.rows N cell edgeID portID dir original live gap
local_atom "recv" => NativeDemands.receiver N cell edgeID portID dir original live gap bounds

local_atom "width₀" => fun i : Fin (list).length => list[i.val].width

include net ids wireFit hk wordFit positive liveWidth in
set_option maxRecDepth 4800 in
set_option maxHeartbeats 1200000 in
/-- The pinned signed route yields exactly the original network's packed
cell labels and the sum of its genuine delivered widths at each receiving
cell, on the native post-interval memory and the actual cube declaration. -/
theorem signed_published_weight_image {I : Type} [Fintype I] {sc : I → Fin a.cells} {sid : I ↪ ℕ} {sw : I → ℕ} {pins}
    (write : SlottedWriter a dir pp lp pins pub mid base sc sid sw)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings before))
    (placed : (pr).Image (readings before) dir.entries (readings mid)) (fit : (pr).Fits w (readings before))
    (hdr : Header head origin a.cables a.cells dir.entries (readings before))
    (scratch : base+7*dir.candidates ≤ origin) (originFits : origin<2^w)
    (teams : dir.teams≤2^w) (procs : dir.processors≤2^w) (fields : dir.fields≤2^w) (literal : dir.literal<2^w)
    (cells : a.cells≤2^w) (stride : a.cellStride≤2^w)
    {R : ℕ} (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (G : List Bool) (claims : List (List Bool)) (pad X : ℕ)
    (raw : Broadcast a.n a.header.d a.header.cap)
    (room : PinnedRawInput (ar := a) (D := dir) («pp» := pp) («lp» := lp) (pub := pub) (slotted := mid) (base := base)
      f old fresh gates outputs width off ell controls G claims pad raw R X)
    (z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg
      (ISA.publish mid head base rows)) (alphabet : 0<a.header.d) :
    let label := meanPackedLabel N cell recv width₀ (List.finRange a.cells) a.n a.header.d alphabet
    let owner := greedyOwner (blocks := a.header.blocks) (K := a.K) (h := a.h) R a.b a.s label recv width₀
    ∀ q : NativeAssignments.Routed (b := a.b) (s := a.s) owner,
      (show a.header.cap=declarationCap a.n a.header.d a.header.blocks a.b a.h a.s by rw [room.geometry]; rfl) ▸
        raw = broadcast a.b a.s q.1 →
      let decl := Scatter.Assignment.Routed.trueDeclaration a.b a.s q.1
      GroupWeights.PhysicalImage (weightLayout a head decl.1.val) (powerHeaderImage a f.dst (readings z.val.2.2))
        a.header.blocks a.b a.K a.h decl label recv width₀ := by
  intro label owner q spells decl
  obtain ⟨_,_,_,cross,delivery,traffic⟩ := signed_published_mean_rows a dir N cell aux siteID edgeID portID F x
    net ids wireFit hk wordFit positive original live liveWidth bounds pub base origin gap before mid
    write img placed fit hdr scratch originFits teams procs fields literal cells stride
  have cap : a.header.cap=declarationCap a.n a.header.d a.header.blocks a.b a.h a.s := by rw [room.geometry]; rfl
  let axis := Fin.ofNat (a.n+1) (readCode (a.n+1) raw.1)
  let decoded : LengthDeclaration a.n a.header.d := (axis,fun pair j => readCode (a.header.cap+1) (raw.2 pair j))
  have valid := (actualMinimum q.1 raw cap spells).1
  obtain ⟨word,counts⟩ := canonicalRead q.1 raw cap spells
  have axisEq : axis=chosen a.b a.s q.1 := Fin.ext ((Nat.mod_eq_of_lt valid.1).trans word)
  have same : decoded=decl := Prod.ext axisEq counts
  rw [←same]
  exact pinned_declaration_image a f old fresh gates outputs width off ell controls G claims pad raw R X room
    N cell recv width₀ alphabet traffic valid reg z

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedPublishedOwner.lean
section

/-! # The receiver on the true published signed packet

The ordered network, demand widths, labels, and routed assignment are fixed
before the attained processor RAM. Actual published rows and the real label
pass recover that owner for each original cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP BurstRAM TeamContraction ProcessorSlots PackedHistoryCircuit Packing RoutingOutputs Crossing
open CellAddresses CellAddressCircuit CellAddressPhysical Packing.Directory BorderVNP.Cube
open Cube.Physical Cube.MeanChoice Cube.LabelIndex
open TeamContraction.JointHeader CubeHeaderInstall LocalRow CubeArena Tally Physical.NativeAssignments
open scoped Classical

variable {D s n d k b w : ℕ} {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (a : CubeArena.Layout) (dir : Directory.Layout) (N : Network D P bits) (cell : N.Site → Fin a.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin a.cables) (portID : P ↪ Fin n)
    (F : Fields s a.cables n a.cells d k b σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (wordFit : b ≤ w) (positive : 0<a.cells)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ j,bits (live j)=dir.block) (bounds : dir.DestinationBounds)
    (pub : Arg → Word w) (base origin gap : ℕ) (before mid : Memory w)

local_atom "head" => (pub 0).val
local_atom "pr" => privateLayout head origin a.cables a.cells dir.entries dir.description gap
local_atom "tables" => bases origin a.cables a.cells dir.entries
local_atom "pp" => ISA.placement (readings mid) (pr).raw
local_atom "lp" => ISA.placement (readings mid) (tables).livePairs
local_atom "rows" => dir.directory pp lp
local_atom "published" => readings (ISA.publish mid head base rows)
local_atom "geometry" => LabelIndex.layout head published
local_atom "list" => NativeDemands.rows N cell edgeID portID dir original live gap
local_atom "recv" => NativeDemands.receiver N cell edgeID portID dir original live gap bounds

local_atom "width₀" => fun i : Fin (list).length => list[i.val].width

include net ids wireFit hk wordFit positive liveWidth in
set_option maxRecDepth 4800 in
set_option maxHeartbeats 1200000 in
/-- Glue the authentic directory publication directly to the post-label owner
word. Neither a receiving permutation nor a physical traffic placement is an
input. Both are read from the actual saved geometry and the native writer. -/
theorem signed_published_owner_word {I : Type} [Fintype I] {sc : I → Fin a.cells} {sid : I ↪ ℕ} {sw : I → ℕ} {pins}
    (write : SlottedWriter a dir pp lp pins pub mid base sc sid sw)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings before))
    (placed : (pr).Image (readings before) dir.entries (readings mid)) (fit : (pr).Fits w (readings before))
    (hdr : Header head origin a.cables a.cells dir.entries (readings before))
    (scratch : base+7*dir.candidates ≤ origin) (originFits : origin<2^w)
    (teams : dir.teams≤2^w) (procs : dir.processors≤2^w) (fields : dir.fields≤2^w) (literal : dir.literal<2^w)
    (cells : a.cells≤2^w) (stride : a.cellStride≤2^w)
    {R : ℕ} (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (G : List Bool) (claims : List (List Bool)) (pad X : ℕ)
    (raw : Broadcast a.n a.header.d a.header.cap)
    (room : PinnedRawInput (ar := a) (D := dir) («pp» := pp) («lp» := lp) (pub := pub) (slotted := mid) (base := base)
      f old fresh gates outputs width off ell controls G claims pad raw R X)
    (z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg
      (ISA.publish mid head base rows)) (alphabet : 0<a.header.d) :
    let label := meanPackedLabel N cell recv width₀ (List.finRange a.cells) a.n a.header.d alphabet
    let owner := greedyOwner (blocks := a.header.blocks) (K := a.K) (h := a.h) R a.b a.s label recv width₀
    ∀ q : NativeAssignments.Routed (b := a.b) (s := a.s) owner,
      (show a.header.cap=declarationCap a.n a.header.d a.header.blocks a.b a.h a.s by rw [room.geometry]; rfl) ▸
        raw = broadcast a.b a.s q.1 →
      let axis := Fin.ofNat (a.n+1) (readCode (a.n+1) raw.1)
      let input := powerHeaderImage a f.dst (readings z.val.2.2)
      ∀ c : Fin a.cells, (a.receivingOwner head axis R input c.val).val = routedOwnerWord a owner label q c.val := by
  obtain ⟨_,_,_,cross,delivery,traffic⟩ := signed_published_mean_rows a dir N cell aux siteID edgeID portID F x
    net ids wireFit hk wordFit positive original live liveWidth bounds pub base origin gap before mid
    write img placed fit hdr scratch originFits teams procs fields literal cells stride
  exact pinned_static_owner_word N a cell recv width₀ f old fresh gates outputs width off ell controls mac reg
    G claims pad X raw room cross delivery.toEmbedding traffic z alphabet

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedPinnedHost.lean
section

/-! # The host of an actual signed chooser prefix on its recovered assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing PackedHistoryCircuit
open BorderVNP.Cube Cube.Physical Cube.Scatter Cube.TeamRows Scatter.Assignment DiagonalTallyPacketEmit
open FiniteEvaluator Evaluator SignedPrep Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit
open Packing.Directory CellAddressPhysical Cube.MeanChoice Cube.LabelIndex Cube.NativeIntervals Cube.HostScatter
open TeamContraction.JointHeader CubeHeaderInstall LocalRow Physical.NativeAssignments
open Diagonal.ExternalSew.Fragments
open private read_write from OAI.Computability.BorderVNP.CubeGroupChargeBounds
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500

private theorem selected_axis_of_cast {n d cap blocks b h K s : ℕ}
    (raw : Broadcast n d cap) (select : Packet n d blocks → Selector n K h)
    (size : cap = declarationCap n d blocks b h s) (same : size ▸ raw=broadcast b s select) :
    Fin.ofNat (n+1) (readCode (n+1) raw.1)=chosen b s select := by
  subst cap
  have fst : raw.1=(broadcast b s select).1 := congrArg Prod.fst same
  rw [fst]
  apply Fin.ext
  simp only [broadcast,read_write,Fin.ofNat,Fin.val_mk,Nat.mod_eq_of_lt (chosen b s select).isLt]

private theorem broadcast_of_decoded {cap teams : ℕ} (a : CubeArena.Layout)
    (own : (Packet a.n a.header.d a.header.blocks → Selector a.n a.K a.h) → Fin a.header.d → Fin (teams+1))
    (q : NativeAssignments.Routed (b:=a.b) (s:=a.s) own) (raw : Broadcast a.n a.header.d cap)
    (size : cap=declarationCap a.n a.header.d a.header.blocks a.b a.h a.s)
    (checked : declarationInRange raw)
    (same : (Fin.ofNat (a.n+1) (readCode (a.n+1) raw.1),fun row j => readCode (cap+1) (raw.2 row j)) =
      (Routed.encode own q).declaration) : size ▸ raw=broadcast a.b a.s q.1 := by
  subst cap
  let words : CheckedBroadcast a := ⟨raw,checked⟩
  exact congrArg Subtype.val ((declared_iff_routeBroadcast a own words q).mp same.symm)

variable {R r t pins₀ link inner e₀ w : ℕ} {Edge : Type} {G : Wiring R r t pins₀ link inner e₀ Edge}
variable {pin : Fin pins₀ → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {histDir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {ownedOrigin ownedStride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L histDir pp lp owner ownedOrigin ownedStride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable (u : Fin (R+1))
variable {D s n d k b : ℕ} {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
    {a : CubeArena.Layout} (dir : Directory.Layout) (N : Network D P bits) (cell : N.Site → Fin a.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin a.cables) (portID : P ↪ Fin n)
    (F : Fields s a.cables n a.cells d k b σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (wordFit : b ≤ w) (positive : 0<a.cells)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ j,bits (live j)=dir.block) (bounds : dir.DestinationBounds)
    (base origin gap : ℕ) (before mid : Memory w)

local_atom "pub" => (H u).pub
local_atom "head" => (pub 0).val
local_atom "pr" => privateLayout head origin a.cables a.cells dir.entries dir.description gap
local_atom "tables" => bases origin a.cables a.cells dir.entries
local_atom "placedOriginal" => ISA.placement (readings mid) (pr).raw
local_atom "placedLive" => ISA.placement (readings mid) (tables).livePairs
local_atom "rows" => dir.directory placedOriginal placedLive
local_atom "published" => readings (ISA.publish mid head base rows)
local_atom "geometry" => LabelIndex.layout head published
local_atom "list" => NativeDemands.rows N cell edgeID portID dir original live gap
local_atom "recv" => NativeDemands.receiver N cell edgeID portID dir original live gap bounds

local_atom "width₀" => fun i : Fin (list).length => list[i.val].width

variable {decl : LengthDeclaration a.n a.header.d}
variable {group : Fin a.header.d → Fin (R+1)} {owned : TeamRows.Returns (Fin (R+1)) a w}

variable {template : Frame} {id : TableEntry a.n a.b a.h a.K a.s → ℕ} {count : ℕ}

local_atom "il" => signedChooserLayout a head origin
variable (alphabet : 0<a.header.d)
local_atom "lab" => meanPackedLabel N cell recv width₀ (List.finRange a.cells) a.n a.header.d alphabet
local_atom "who" => greedyOwner (blocks:=a.header.blocks) (K:=a.K) (h:=a.h) R a.b a.s lab recv width₀
local_atom "entryMem" => Packing.Directory.ISA.publish mid head base rows

include net ids wireFit hk wordFit positive liveWidth in
/-- On the team's actual interval return and writer history the entire host reads its
canonical sparse rows; its physical receiving cell uses that same assignment's greedy owner. -/
theorem SharedWriters.signed_pinned_host
    {I : Type} [Fintype I] {sc : I → Fin a.cells} {sid : I ↪ ℕ} {sw : I → ℕ} {sourcePins}
    (write : SlottedWriter a dir placedOriginal placedLive sourcePins pub mid base sc sid sw)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings before))
    (place : (pr).Image (readings before) dir.entries (readings mid)) (fit : (pr).Fits w (readings before))
    (hdr : Header head origin a.cables a.cells dir.entries (readings before))
    (scratch : base+7*dir.candidates≤origin) (originFits : origin<2^w)
    (teams : dir.teams≤2^w) (procs : dir.processors≤2^w) (fields : dir.fields≤2^w) (literal : dir.literal<2^w)
    (cells : a.cells≤2^w) (stride : a.cellStride≤2^w) (below : origin+3*a.cables≤a.header.header)
    {bf : BroadcastFrame} {old : Fin 81 → Word w} {fresh gates outputs width off ell controls X : ℕ}
    {inputBits : List Bool} {claims : List (List Bool)} {pad : ℕ} {raw : Broadcast a.n a.header.d a.header.cap}
    (room : PinnedRawInput (ar:=a) (D:=dir) (pp:=placedOriginal) (lp:=placedLive) («pub»:=pub) (slotted:=mid) (base:=base)
      bf old fresh gates outputs width off ell controls inputBits claims pad raw R X)
    (writer : SharedWriters f g src) (symbols : SymbolFrame g (src anchor) a.header.blocks a.K a.h decl group)
    (handoff : OwnedHandoff f g src a decl group template id count owned)
    (q : NativeAssignments.Routed (b:=a.b) (s:=a.s) who)
    (receipt : ObservedOwned a decl group owned who (f.receivedRows g group) q)
    (decoded : (Fin.ofNat (a.n+1) (readCode (a.n+1) raw.1),fun pair j => readCode (a.header.cap+1) (raw.2 pair j))=decl)
    {reg rt : Bank w} {last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory a.n (Cube.Tally.selectorWidth a.n a.K a.h) pub (H u).macros reg entryMem es rt last)
    (ready : DataReady pub W.dataInput) (records : (DataWriter.layout (readings pub) (readings W.dataInput)).output=a.records)
    (source : src u=readings W.sharedInput) :
    ∃ z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub (H u).macros reg entryMem,
    let axis := chosen a.b a.s q.1
    let frame := readings (owned.pub u) 0
    let input := powerHeaderImage a bf.dst (readings z.val.2.2)
    CubeAllocation.HostRetention a frame published (readings W.dataInput) (readings (owned.output u)) ∧
    NativeEntry a frame controls axis R input published (readings W.dataInput) ∧
    (∀ c : Fin a.cells, (a.receivingOwner frame axis R input c.val).val=routedOwnerWord a who lab q c.val) ∧
    published (frame+72)=a.hostDirectory ∧
    ((hostLayout owned.pub owned.output u).packets=a.header.packetBase ∧ (hostLayout owned.pub owned.output u).singles=a.singleBank) ∧
    ∃ earlier : ℕ → ℕ, ∃ row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin a.cables,
      (∀ e, (row (NativeDemands.cableOrder N cell edgeID e)).val=(edgeID e.val).val) ∧
      PhysicalRows N cell il earlier (NativeDemands.cableOrder N cell edgeID) row Fin.valEmbedding lab
        (productCode a.n a.header.d a.alphabet rfl) ∧ (il).Image earlier a.cables (readings z.val.2.2) ∧
      ResidentRows (hostLayout owned.pub owned.output u) il earlier (readings z.val.2.2) (readings (owned.output u))
        a.n a.header.d a.header.blocks a.b a.h a.K a.s := by
  obtain ⟨tr,midReg,selected,run,_,_,beforeWriter,_⟩ :=
    write.raw_schedule bf old fresh gates outputs width off ell controls (H u).macros reg inputBits claims pad raw R X
      room.boot room.geometry room.frameSpace room.copied room.alphabet room.blocks room.bank room.arena room.labels
      room.cells room.teamCount room.teamArena room.budget room.million room.scaled room.controlLow room.pointers
      room.processors room.payload room.fields room.rawSpace room.records
  let z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub (H u).macros reg entryMem :=
    ⟨⟨tr,midReg,selected⟩,run⟩
  have rawRead := broadcast_of_decoded a who q raw
    (show a.header.cap=declarationCap a.n a.header.d a.header.blocks a.b a.h a.s by rw [room.geometry]; rfl)
    (beforeWriter.sound W.prefixRun).1.1 (decoded.trans receipt.observed.1.symm)
  have axisRead := selected_axis_of_cast raw q.1 (b:=a.b) (s:=a.s)
    (show a.header.cap=declarationCap a.n a.header.d a.header.blocks a.b a.h a.s by rw [room.geometry]; rfl) rawRead
  have declAxis : chosen a.b a.s q.1=decl.1 := congrArg Prod.fst receipt.observed.1
  have entry : NativeEntry a head controls decl.1 R (powerHeaderImage a bf.dst (readings z.val.2.2))
      published (readings W.dataInput) :=
    (axisRead.trans declAxis) ▸ (beforeWriter.sound W.prefixRun).2.1
  refine ⟨z,?_⟩
  intro axis frame input
  have chooser := signed_published_interval_rows a dir N cell aux siteID edgeID portID F x net ids wireFit hk wordFit positive
    original live liveWidth bounds pub base origin gap before mid write img place fit hdr scratch originFits teams procs fields
    literal cells stride room below z.property
  have addresses := room.signed_host_operands
  have physical := writer.published_host_rows symbols handoff receipt u W ready records source N cell edgeID lab il rfl rfl rfl
    entry addresses.1 addresses.2.1 addresses.2.2 (by
      obtain ⟨mem,run,fit,fields,cables,low,row,ids,physicalRows⟩ := chooser
      exact ⟨mem,run,fit,fields,cables,low,row,fun e => congrArg Fin.val (ids e),physicalRows⟩)
  have whoReads := signed_published_owner_word a dir N cell aux siteID edgeID portID F x net ids wireFit hk wordFit positive
    original live liveWidth bounds pub base origin gap before mid write img place fit hdr scratch originFits teams procs fields
    literal cells stride bf old fresh gates outputs width off ell controls (H u).macros reg inputBits claims pad X raw room z alphabet q rawRead
  have frameRead : frame=head := congrFun (congrArg readings (handoff.pub u)) 0
  have host : published (head+72)=a.hostDirectory := by
    have room' := room.arena
    obtain ⟨_,_,_,_,_,_,_,_⟩ := a.writer_order
    exact room.boot.arenaOperand a old fresh inputBits.length gates outputs width off ell
      (k:=72) (value:=a.hostDirectory) rfl (by omega)
  have srcPointers : CubeAllocation.HostPointers a g.frame (src u) := by
    rw [handoff.frame u,source]
    exact room.signed_host_pointers.after_data W entry ready records room.frameSpace
  have hostWords := writer.owned_host_words symbols handoff receipt u srcPointers
  exact ⟨physical.1,physical.2.1,fun c => by
    change (a.receivingOwner frame (chosen a.b a.s q.1) R input c.val).val=_
    rw [frameRead,←axisRead]
    exact whoReads c,frameRead ▸ host,⟨hostWords.2.1,hostWords.2.2.1⟩,physical.2.2⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalPinnedBroadcastReadback.lean
section

/-! # Recover the exact accepted signed broadcast from its returned writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally LocalRow CubeArena CubeHeaderInstall
open TeamContraction.JointHeader Transmission DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pins : Pins.Layout} {slotted : Memory w} {base : ℕ}
    {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {widths : I → ℕ}
    (P : SlottedWriter ar D pp lp pins pub slotted base cell id widths)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (raw : Broadcast ar.n ar.header.d ar.header.cap)
    (R X : ℕ)
    (room : SignedPrep.PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=slotted) (base:=base)
      f old fresh gates outputs width off ell controls G claims pad raw R X)
local_atom "published" => Packing.Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp)

open OAI.Computability.BorderVNP.TeamContraction (broadcast_of_decoded)

include P room in
set_option maxHeartbeats 1200000 in

/-- The returning public checker first proves the Boolean spelling is in
range. Agreement of its decoded numbers with the routed assignment then
determines all bits of the original broadcast. -/
theorem WriterHistory.broadcast_of_pinned_decode {reg doneReg : Bank w} {es : List (TeamRAM.Event w)} {doneMem : Memory w}
    (W : WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) pub mac reg published es doneReg doneMem)
    (own : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) own)
    (same : (Fin.ofNat (ar.n+1) (readCode (ar.n+1) raw.1),fun pair j => readCode (ar.header.cap+1) (raw.2 pair j)) =
      Scatter.Assignment.Routed.trueDeclaration ar.b ar.s q.1) :
    (show ar.header.cap=declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s by rw [room.geometry]; rfl) ▸
      raw=broadcast ar.b ar.s q.1 := by
  obtain ⟨_,_,_,_,_,_,beforeWriter,_⟩ :=
    P.raw_schedule f old fresh gates outputs width off ell controls mac reg G claims pad raw R X room.boot room.geometry
      room.frameSpace room.copied room.alphabet room.blocks room.bank room.arena room.labels room.cells room.teamCount
      room.teamArena room.budget room.million room.scaled room.controlLow room.pointers room.processors room.payload room.fields
      room.rawSpace room.records
  exact broadcast_of_decoded ar own q raw _ (beforeWriter.sound W.prefixRun).1.1 same

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalJointPublishedHostTables.lean
section

/-! # Simultaneous signed host tables on the original owners -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open VPVNP BurstRAM Crossing Packing Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical
open Packing.RoutingOutputs BorderVNP.Cube Cube.Physical Cube.NativeIntervals Cube.HostScatter
open RoutingISA RoutingISA.Evaluator FiniteEvaluator ParseBatchSort PackedHistoryCircuit
open scoped Classical
set_option maxHeartbeats 1000000

variable {D R sz n d k b w geo base gap A : ℕ} {P σ : Type} [Fintype P] [Fintype σ]
    {bits : P → ℕ} (task : SignedTaskArena.Layout) (dir : Directory.Layout)

variable (N : Network D P bits) (cell : N.Site → Fin task.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin sz) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin n)
    (F : Fields sz task.cube.cables n task.cube.cells d k b σ) {old : Fin dir.entries → Fin sz} {ports : Fin A → Fin n}
    (pub : Fin (R+1) → Arg → Word w) (profile mid out : Fin (R+1) → Memory w)
    (pp lp : Fin (R+1) → ℕ → ℕ × ℕ) (x : Fin (R+1) → σ → Bool)
    (B : Fin (R+1) → BroadcastFrame) {pin : Fin (R+1) → Pins.Layout}
    (fields : ∀ u, Pins.ProcessorFields (pin u)) {guess : Fin (R+1) → ℕ → Bool}
    {controls : Fin (R+1) → ℕ}

local notation3 (prettyPrint := false) "frame(" u ")" => (pub u 0).val
local notation3 (prettyPrint := false) "published(" u ")" => Directory.ISA.publish (mid u) (frame(u)) base (dir.directory (pp u) (lp u))
local notation3 (prettyPrint := false) "pr(" u ")" => privateLayout (frame(u)) geo task.cube.cables task.cube.cells dir.entries dir.description gap

variable (label : Fin task.cube.cells → Label (task.cube.n+1) task.cube.header.d)
    (owners : (Packet task.cube.n task.cube.header.d task.cube.header.blocks → Selector task.cube.n task.cube.K task.cube.h) → Fin task.cube.header.d → Fin (R+1))
    (q : NativeAssignments.Routed (b:=task.cube.b) (s:=task.cube.s) owners)
set_option quotPrecheck false in
local_atom "axis" => chosen task.cube.b task.cube.s q.1
local_atom "Cables" => Fintype.card (N.CrossingEdge cell)


/-- Assemble the independently reached signed hosts on the common frame of the joint
writer. Each tuple is produced by `SharedWriters.signed_pinned_host` from its original
publication and writer path. The ordered rows and interval memories can differ
between teams before the native sparse ordinals are identified. -/
theorem HostTables.ofSignedHosts {common : ℕ} (frames : ∀ u,frame(u)=common)
    (rep : ∀ u, Represents N cell aux siteID edgeID portID F (x u)) (ids : ∀ c,(F.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (img : ∀ u, Image F old ports (x u) geo (readings (profile u)))
    (place : ∀ u, (pr(u)).Image (readings (profile u)) dir.entries (readings (mid u)))
    (hdr : ∀ u, Header (frame(u)) geo task.cube.cables task.cube.cells dir.entries (readings (profile u)))
    (first : ∀ u, frame(u)+112 ≤ base) (reserve : base+7*dir.candidates ≤ geo)
    (endGeo : geo+5*task.cube.cables ≤ task.cube.header.header)
    (source : ∀ u, ProfileRouteInputs (fields u) (B u) (pub u) (guess u) (published(u)))
    (team : ∀ u,(B u).team=u.val)
    {original : Fin dir.entries → N.Site}
    (capacity : ∀ c, suppliedSize N cell c+gap+(∑ j,if cell (original j)=c then dir.description else 0) ≤ task.cube.cellStride)
    (attained : ∀ u, ∃ written input scan : ℕ → ℕ,
      CubeAllocation.HostRetention task.cube (frame(u)) (readings (published(u))) written (readings (out u)) ∧
      NativeEntry task.cube (frame(u)) (controls u) axis R input (readings (published(u))) written ∧
      (∀ c : Fin task.cube.cells,(task.cube.receivingOwner (frame(u)) axis R input c.val).val=
        SignedPrep.routedOwnerWord task.cube owners label q c.val) ∧
      readings (published(u)) ((frame(u))+72)=task.cube.hostDirectory ∧
      ∃ earlier : ℕ → ℕ, ∃ row : Fin Cables ↪o Fin task.cube.cables,
        (∀ e,(row (NativeDemands.cableOrder N cell edgeID e)).val=(edgeID e.val).val) ∧
        PhysicalRows N cell (SignedPrep.signedChooserLayout task.cube (frame(u)) geo) earlier
          (NativeDemands.cableOrder N cell edgeID) row Fin.valEmbedding label
          (productCode task.cube.n task.cube.header.d task.cube.alphabet rfl) ∧
        (SignedPrep.signedChooserLayout task.cube (frame(u)) geo).Image earlier task.cube.cables scan ∧
        ResidentRows (hostLayout pub out u) (SignedPrep.signedChooserLayout task.cube (frame(u)) geo) earlier scan
          (readings (out u)) task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.K task.cube.s) :
    ∃ scan before : Fin (R+1) → ℕ → ℕ, ∃ row : Fin Cables ↪o Fin task.cube.cables,
      HostTables (blocks:=task.cube.header.blocks) (b:=task.cube.b) (h:=task.cube.h) (K:=task.cube.K) (s:=task.cube.s)
        N cell edgeID portID (SignedPrep.signedChooserLayout task.cube common geo) (NativeDemands.cableOrder N cell edgeID)
        row label axis (owners q.1) Fin.valEmbedding pub out task.cube.cellBank task.cube.cellStride before scan rfl := by
  classical
  choose written input scan keep entry selected pointer earlier row aligned phy interval resident using attained
  refine ⟨scan,HostTables.ofPublications task dir N cell aux siteID edgeID portID F pub profile mid out pp lp x B fields
    label owners q rep ids fieldRoom img place hdr first reserve endGeo keep entry source team selected pointer capacity
    (SignedPrep.signedChooserLayout task.cube common geo) rfl rfl scan ?_⟩
  intro u
  rw [←frames u]
  exact ⟨earlier u,NativeDemands.cableOrder N cell edgeID,row u,aligned u,phy u,interval u,resident u⟩

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalMatchingHostTables.lean
section

/-! # Joint host rows from the actual matching signed writer histories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing PackedHistoryCircuit
open BorderVNP.Cube Cube.Physical Cube.Scatter Cube.TeamRows Scatter.Assignment DiagonalTallyPacketEmit
open FiniteEvaluator Evaluator SignedPrep Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit
open Packing.Directory CellAddressPhysical Cube.MeanChoice Cube.LabelIndex Cube.NativeIntervals Cube.HostScatter
open TeamContraction.JointHeader CubeHeaderInstall LocalRow Physical.NativeAssignments
open Diagonal.ExternalSew.Fragments
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500

variable {R r t pins₀ link inner e₀ w : ℕ} {Edge : Type} {G : Wiring R r t pins₀ link inner e₀ Edge}
variable {pin : Fin pins₀ → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {histDir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {ownedOrigin ownedStride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L histDir pp lp owner ownedOrigin ownedStride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}

variable (task : SignedTaskArena.Layout) (dir : Directory.Layout)
    {D sz n d k b : ℕ} {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin task.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin sz) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin n)
    (F : Fields sz task.cube.cables n task.cube.cells d k b σ) (x : Fin (R+1) → σ → Bool)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (bounds : dir.DestinationBounds) (base geo gap : ℕ) (profile mid : Fin (R+1) → Memory w)
    {decl : LengthDeclaration task.cube.n task.cube.header.d} {group : Fin task.cube.header.d → Fin (R+1)}
    {owned : TeamRows.Returns (Fin (R+1)) task.cube w}
    {template : Frame} {id : TableEntry task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s → ℕ} {count : ℕ}
    (alphabet : 0<task.cube.header.d)

local notation3 (prettyPrint := false) "head(" u ")" => ((H u).pub 0).val
local notation3 (prettyPrint := false) "pr(" u ")" => privateLayout (head(u)) geo task.cube.cables task.cube.cells dir.entries dir.description gap
local_atom "tabs" => bases geo task.cube.cables task.cube.cells dir.entries
local notation3 (prettyPrint := false) "p₀(" u ")" => ISA.placement (readings (mid u)) (pr(u)).raw
local notation3 (prettyPrint := false) "l₀(" u ")" => ISA.placement (readings (mid u)) (tabs).livePairs
local notation3 (prettyPrint := false) "published(" u ")" => ISA.publish (mid u) (head(u)) base (dir.directory (p₀(u)) (l₀(u)))
local_atom "dataRows" => NativeDemands.rows N cell edgeID portID dir original live gap
local_atom "recv" => NativeDemands.receiver N cell edgeID portID dir original live gap bounds
local_atom "amount" => fun i : Fin (dataRows).length => dataRows[i.val].width
local_atom "labels" => meanPackedLabel N cell recv amount (List.finRange task.cube.cells) task.cube.n task.cube.header.d alphabet
local_atom "ownerMap" => greedyOwner (blocks:=task.cube.header.blocks) (K:=task.cube.K) (h:=task.cube.h) R task.cube.b task.cube.s labels recv amount

/-- The actual matching assignment replay and its interpreters' raw publication and
writer histories produce the full host tables on all its owned output memories.
The common frame and the assigned teams are read from this joint handoff. -/
theorem SharedWriters.matching_host_tables
    (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) task.cube.header.blocks task.cube.K task.cube.h decl group)
    (handoff : OwnedHandoff f g src task.cube decl group template id count owned)
    (matchQ : Matching task.cube ownerMap decl (f.receivedRows g group))
    (observed : ObservedOwned task.cube decl group owned ownerMap (f.receivedRows g group) matchQ.val)
    (net : ∀ u, Represents N cell aux siteID edgeID portID F (x u)) (ids : ∀ c,(F.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k≤b) (wordFit : b≤w) (positive : 0<task.cube.cells) (liveWidth : ∀ j,bits (live j)=dir.block)
    (img : ∀ u, Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) (x u) geo (readings (profile u)))
    (place : ∀ u,(pr(u)).Image (readings (profile u)) dir.entries (readings (mid u)))
    (fit : ∀ u,(pr(u)).Fits w (readings (profile u)))
    (hdr : ∀ u,Header (head(u)) geo task.cube.cables task.cube.cells dir.entries (readings (profile u)))
    (reserve : base+7*dir.candidates≤geo) (endGeo : geo+5*task.cube.cables≤task.cube.header.header)
    (geoFit : geo<2^w) (teams : dir.teams≤2^w) (procs : dir.processors≤2^w) (fields : dir.fields≤2^w)
    (literal : dir.literal<2^w) (cells : task.cube.cells≤2^w) (stride : task.cube.cellStride≤2^w)
    (capacity : ∀ c,suppliedSize N cell c+gap+(∑ j,if cell (original j)=c then dir.description else 0)≤task.cube.cellStride)
    {I : Type} [Fintype I] {sc : I → Fin task.cube.cells} {sid : I ↪ ℕ} {sw : I → ℕ}
    {ps : Fin (R+1) → Pins.Layout} (B : Fin (R+1) → BroadcastFrame) (processor : ∀ u,Pins.ProcessorFields (ps u))
    {guess : Fin (R+1) → ℕ → Bool} (source : ∀ u,ProfileRouteInputs (processor u) (B u) (H u).pub (guess u) (published(u)))
    (team : ∀ u,(B u).team=u.val)
    (write : ∀ u,SlottedWriter task.cube dir (p₀(u)) (l₀(u)) (ps u) (H u).pub (mid u) base sc sid sw)
    {old : Fin (R+1) → Fin 81 → Word w} {fresh gates outputs width off ell controls X : ℕ}
    {Gbits : Fin (R+1) → List Bool} {claims : Fin (R+1) → List (List Bool)} {pad : Fin (R+1) → ℕ}
    {raw : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    (room : ∀ u,PinnedRawInput (ar:=task.cube) (D:=dir) (pp:=p₀(u)) (lp:=l₀(u)) (pub:=(H u).pub)
      (slotted:=mid u) (base:=base) (B u) (old u) fresh gates outputs width off ell controls
      (Gbits u) (claims u) (pad u) raw R X)
    (decoded : (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) raw.1),
      fun row j => readCode (task.cube.header.cap+1) (raw.2 row j))=decl)
    (history : ∀ u, ∃ (regs lastReg : Bank w) (events : List (TeamRAM.Event w)) (last : Memory w)
      (W : WriterHistory task.cube.n (Cube.Tally.selectorWidth task.cube.n task.cube.K task.cube.h)
        (H u).pub (H u).macros regs (published(u)) events lastReg last),
      DataReady (H u).pub W.dataInput ∧
      (DataWriter.layout (readings (H u).pub) (readings W.dataInput)).output=task.cube.records ∧
      src u=readings W.sharedInput) :
    (∀ u,(hostLayout owned.pub owned.output u).packets=task.cube.header.packetBase ∧
      (hostLayout owned.pub owned.output u).singles=task.cube.singleBank) ∧
    ∃ scan before : Fin (R+1) → ℕ → ℕ, ∃ row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin task.cube.cables,
      HostTables (blocks:=task.cube.header.blocks) (b:=task.cube.b) (h:=task.cube.h) (K:=task.cube.K) (s:=task.cube.s)
        N cell edgeID portID (SignedPrep.signedChooserLayout task.cube g.frame geo) (NativeDemands.cableOrder N cell edgeID)
        row labels (chosen task.cube.b task.cube.s matchQ.val.1) group Fin.valEmbedding owned.pub owned.output
        task.cube.cellBank task.cube.cellStride before scan rfl := by
  choose regs lastReg events last W ready records shared using history
  have reached (u : Fin (R+1)) :=
    writer.signed_pinned_host u dir N cell aux siteID edgeID portID F (x u) (net u) ids fieldRoom hk wordFit positive
      original live liveWidth bounds base geo gap (profile u) (mid u) alphabet (write u) (img u) (place u) (fit u)
      (hdr u) reserve geoFit teams procs fields literal cells stride (by omega) (room u) symbols handoff matchQ.val
      observed decoded (W u) (ready u) (records u) (shared u)
  refine ⟨fun u => ?_,?_⟩
  · obtain ⟨_,_,_,_,_,pointers,_⟩ := reached u
    exact pointers
  have pubs : owned.pub=(fun u => (H u).pub) := funext handoff.pub
  let target (chosenGroup : Fin task.cube.header.d → Fin (R+1)) (chosenPub : Fin (R+1) → Arg → Word w) : Prop :=
    ∃ scan before : Fin (R+1) → ℕ → ℕ, ∃ row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin task.cube.cables,
      HostTables (blocks:=task.cube.header.blocks) (b:=task.cube.b) (h:=task.cube.h) (K:=task.cube.K) (s:=task.cube.s)
        N cell edgeID portID (SignedPrep.signedChooserLayout task.cube g.frame geo) (NativeDemands.cableOrder N cell edgeID)
        row labels (chosen task.cube.b task.cube.s matchQ.val.1) chosenGroup Fin.valEmbedding chosenPub owned.output
        task.cube.cellBank task.cube.cellStride before scan rfl
  change target group owned.pub
  apply (congrArg₂ target observed.allocation pubs.symm).mp
  refine HostTables.ofSignedHosts (controls:=fun _ => controls) task dir N cell aux siteID edgeID portID F (fun u => (H u).pub)
    profile mid owned.output (fun u => p₀(u)) (fun u => l₀(u)) x B processor labels ownerMap matchQ.val
    (fun u => (handoff.frame u).symm) net ids fieldRoom img place hdr (fun u => (write u).rawStart) reserve endGeo
    source team capacity ?_
  intro u
  obtain ⟨z,retention,entry,selected,pointer,_,earlier,row,aligned,physical,interval,resident⟩ := reached u
  refine ⟨readings (W u).dataInput,powerHeaderImage task.cube (B u).dst (readings z.val.2.2),
    readings z.val.2.2,?_⟩
  rw [handoff.pub u] at retention entry selected pointer
  change ResidentRows (HostScatter.Layout.fromFrame (readings (owned.pub u) 0) (readings (owned.output u))) _ _ _ _ _ _ _ _ _ _ _ at resident
  rw [handoff.pub u] at resident
  exact ⟨retention,entry,selected,pointer,earlier,row,aligned,physical,interval,resident⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedPinnedArgumentRows.lean
section

/-! # The genuine signed source publication supplies the pre-call owned clock -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing PackedHistoryCircuit
open BorderVNP.Cube Cube.Physical Cube.Scatter Cube.TeamRows Scatter.Assignment DiagonalTallyPacketEmit
open FiniteEvaluator Evaluator SignedPrep Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit
open Packing.Directory CellAddressPhysical Cube.MeanChoice Cube.LabelIndex Cube.NativeIntervals Cube.HostScatter
open TeamContraction.JointHeader CubeHeaderInstall LocalRow Physical.NativeAssignments
open Diagonal.ExternalSew.Fragments
open private pointer_fit from OAI.Computability.BorderVNP.DiagonalRoutedOriginalOwnerWords
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500

variable {R r t pins₀ link inner e₀ w : ℕ} {Edge : Type} {G : Wiring R r t pins₀ link inner e₀ Edge}
variable {pin : Fin pins₀ → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {histDir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {ownedOrigin ownedStride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L histDir pp lp owner ownedOrigin ownedStride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable (u : Fin (R+1))
variable {D s n d k b : ℕ} {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
    {task : SignedTaskArena.Layout} (dir : Directory.Layout) (N : Network D P bits) (cell : N.Site → Fin task.cube.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin n)
    (F : Fields s task.cube.cables n task.cube.cells d k b σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (wordFit : b ≤ w) (positive : 0<task.cube.cells)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ j,bits (live j)=dir.block) (bounds : dir.DestinationBounds)
    (base origin gap : ℕ) (before mid : Memory w)

local_atom "pub" => (H u).pub
local_atom "head" => (pub 0).val
local_atom "pr" => privateLayout head origin task.cube.cables task.cube.cells dir.entries dir.description gap
local_atom "tables" => bases origin task.cube.cables task.cube.cells dir.entries
local_atom "placedOriginal" => ISA.placement (readings mid) (pr).raw
local_atom "placedLive" => ISA.placement (readings mid) (tables).livePairs
local_atom "rows" => dir.directory placedOriginal placedLive
local_atom "published" => readings (ISA.publish mid head base rows)
local_atom "geometry" => LabelIndex.layout head published
local_atom "list" => NativeDemands.rows N cell edgeID portID dir original live gap
local_atom "recv" => NativeDemands.receiver N cell edgeID portID dir original live gap bounds

local_atom "width₀" => fun i : Fin (list).length => list[i.val].width

variable {decl : LengthDeclaration task.cube.n task.cube.header.d}
variable {group : Fin task.cube.header.d → Fin (R+1)}

variable {template : Frame} {id : TableEntry task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s → ℕ} {count : ℕ}

variable (U : Fin (R+1) → PinStart SparseExterior.driver e₀ w)
    (active : PinStart.JointPrefix id U)
local_atom "owned" => PinStart.ownedVisits (ar:=task.cube) U active
local_atom "v" => PinStart.visits id U (active u)
local_atom "il" => signedChooserLayout task.cube head origin
variable (alphabet : 0<task.cube.header.d)
local_atom "lab" => meanPackedLabel N cell recv width₀ (List.finRange task.cube.cells) task.cube.n task.cube.header.d alphabet
local_atom "who" => greedyOwner (blocks:=task.cube.header.blocks) (K:=task.cube.K) (h:=task.cube.h) R task.cube.b task.cube.s lab recv width₀
local_atom "entryMem" => Packing.Directory.ISA.publish mid head base rows

include net ids wireFit hk wordFit positive liveWidth in
/-- The checked signed publication on the original network determines the
physical padding guard and cable clock at this team's genuine owned return.
The same selected interval and declared tableau supply its group-weight image. -/
theorem SharedWriters.signed_pinned_argument_rows
    {I : Type} [Fintype I] {sc : I → Fin task.cube.cells} {sid : I ↪ ℕ} {sw : I → ℕ} {sourcePins}
    (write : SlottedWriter task.cube dir placedOriginal placedLive sourcePins pub mid base sc sid sw)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings before))
    (place : (pr).Image (readings before) dir.entries (readings mid)) (fit : (pr).Fits w (readings before))
    (hdr : Header head origin task.cube.cables task.cube.cells dir.entries (readings before))
    (scratch : base+7*dir.candidates≤origin) (originFits : origin<2^w)
    (teams : dir.teams≤2^w) (procs : dir.processors≤2^w) (fields : dir.fields≤2^w) (literal : dir.literal<2^w)
    (cells : task.cube.cells≤2^w) (stride : task.cube.cellStride≤2^w) (below : origin+3*task.cube.cables≤task.cube.header.header)
    {bf : BroadcastFrame} {old : Fin 81 → Word w} {fresh gates outputs width off ell controls X : ℕ}
    {inputBits : List Bool} {claims : List (List Bool)} {pad : ℕ} {raw : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    (room : PinnedRawInput (ar:=task.cube) (D:=dir) (pp:=placedOriginal) (lp:=placedLive) («pub»:=pub) (slotted:=mid) (base:=base)
      bf old fresh gates outputs width off ell controls inputBits claims pad raw R X)
    (writer : SharedWriters f g src) (symbols : SymbolFrame g (src anchor) task.cube.header.blocks task.cube.K task.cube.h decl group)
    (handoff : OwnedHandoff f g src task.cube decl group template id count owned)
    (q : NativeAssignments.Routed (b:=task.cube.b) (s:=task.cube.s) who)
    (receipt : ObservedOwned task.cube decl group owned who (f.receivedRows g group) q)
    (decoded : (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) raw.1),
      fun pair j => readCode (task.cube.header.cap+1) (raw.2 pair j))=decl)
    {reg rt : Bank w} {last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory task.cube.n (Cube.Tally.selectorWidth task.cube.n task.cube.K task.cube.h) pub (H u).macros reg entryMem es rt last)
    (ready : DataReady pub W.dataInput) (records : (DataWriter.layout (readings pub) (readings W.dataInput)).output=task.cube.records)
    (source : src u=readings W.sharedInput)
    (templateFit : LocalRow.templateLimit task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s<2^w)
    (site : bf.team=u.val)
    (cap : ∀ pair, load (cablePair (NativeDemands.cableOrder N cell edgeID) (crossSrc N cell) (crossDst N cell) lab)
      (crossWidth N cell ∘ (NativeDemands.cableOrder N cell edgeID).symm) pair ≤ task.cube.header.blocks*(task.cube.h*task.cube.b)) :
    ∃ z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub (H u).macros reg entryMem,
      let here := readings (U u).pub 0
      let mem := readings (v).owned.val.2.2
      let native := HostScatter.Layout.fromFrame here mem
      let prof := powerHeaderImage task.cube bf.dst (readings z.val.2.2)
      GroupWeights.PhysicalImage (weightLayout task.cube here decl.1.val) prof task.cube.header.blocks task.cube.b task.cube.K task.cube.h decl lab recv width₀ ∧
      (∃ scheduled, GroupWeights.ScheduleResult (weightLayout task.cube here decl.1.val) (teamLayout task.cube R) prof scheduled ∧
        CubeArena.DirectoryImage task.cube here controls decl.1 R prof scheduled (readings W.dataInput) ∧
        (TeamBudget.Layout.mk (R+1) X task.cube.teamTotals).Passes scheduled) ∧
      Padding.Returned task.cube decl.1 group u here w mem (fun k => readings z.val.2.2 ((il).widths+k)) ∧
      ∃ _ : native.ScheduledCables mem (task.cube.header.blocks*(task.cube.h*task.cube.b)) decl.1 (fun x => (group x).val),
        native.team=u.val ∧ native.count=task.cube.cables := by
  have rawRead := W.broadcast_of_pinned_decode write bf old fresh gates outputs width off ell controls inputBits claims pad raw R X
    room who q (decoded.trans receipt.observed.1.symm)
  obtain ⟨z,_,entry,_⟩ := writer.signed_pinned_host u dir N cell aux siteID edgeID portID F x net ids wireFit hk
    wordFit positive original live liveWidth bounds base origin gap before mid alphabet write img place fit hdr scratch originFits
    teams procs fields literal cells stride below room symbols handoff q receipt decoded W ready records source
  refine ⟨z,?_⟩
  intro here mem native prof
  obtain ⟨before₀,interval,intervalFit,fields₀,columns,low,row,_,physical⟩ :=
    signed_published_interval_rows task.cube dir N cell aux siteID edgeID portID F x net ids wireFit hk wordFit positive
      original live liveWidth bounds pub base origin gap before mid write img place fit hdr scratch originFits teams procs
      fields literal cells stride room below z.property
  let recovered := Scatter.Assignment.Routed.trueDeclaration task.cube.b task.cube.s q.1
  have image : GroupWeights.PhysicalImage (weightLayout task.cube head recovered.1.val) prof
      task.cube.header.blocks task.cube.b task.cube.K task.cube.h recovered lab recv width₀ := signed_published_weight_image task.cube dir N cell aux siteID edgeID portID F x net ids wireFit hk wordFit positive
    original live liveWidth bounds pub base origin gap before mid write img place fit hdr scratch originFits teams procs fields
    literal cells stride bf old fresh gates outputs width off ell controls (H u).macros reg inputBits claims pad X raw room z alphabet q rawRead
  have trueDecl : Scatter.Assignment.Routed.trueDeclaration task.cube.b task.cube.s q.1=decl := receipt.observed.1
  change recovered=decl at trueDecl
  rw [trueDecl] at image
  have axis : chosen task.cube.b task.cube.s q.1=decl.1 := congrArg Prod.fst trueDecl
  change NativeEntry task.cube here controls (chosen task.cube.b task.cube.s q.1) R prof published (readings W.dataInput) at entry
  rw [axis] at entry
  have hereEq : here=head := congrFun (congrArg readings (handoff.pub u)) 0
  have fixed : CubeAllocation.HostPointers task.cube head published := by
    intro idx member value operand
    exact room.boot.arenaOperand task.cube old fresh inputBits.length gates outputs width off ell operand
      (pointer_fit task.cube room.arena templateFit member operand)
  have cableCount : readings entryMem (head+7)=task.cube.cables := by
    obtain ⟨_,edges,_,_,_,_,_,_,_,_⟩ := signed_published_cable_rows task.cube dir N cell aux siteID edgeID portID F x
      net ids wireFit hk wordFit positive original live liveWidth bounds pub base origin gap before mid
      write img place fit hdr scratch originFits teams procs fields literal cells stride
    exact edges
  have teamWord : readings entryMem head=u.val := room.boot.team.trans site
  have entryHere := entry
  rw [hereEq] at entry
  have paid := SharedWriters.owned_argument_rows (a:=task) (f:=f) (q:=q) (ctl:=controls) (broadcast:=bf.dst) U active lab recv width₀ writer symbols handoff receipt u W ready records source
    N cell (signedChooserLayout task.cube head origin) (readings before₀) (readings z.val.2.2) rfl physical interval
    intervalFit fields₀ rfl columns rfl low fixed teamWord cableCount cap entry image
  obtain ⟨scheduled,schedule,remaining⟩ := entryHere.image
  have useSchedule := schedule
  rw [hereEq,←trueDecl] at useSchedule
  have budget := W.pinned_budget_on_return write bf old fresh gates outputs width off ell controls inputBits claims pad raw R X
    room z q.1 rawRead scheduled useSchedule
  rw [←hereEq] at image
  exact ⟨image,⟨scheduled,schedule,remaining,budget⟩,paid⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCandidateIntervalRows.lean
section

/-! # The physical interval pass of a returned signed candidate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP BurstRAM TeamContraction ProcessorSlots PackedHistoryCircuit Packing RoutingOutputs Crossing
open CellAddresses CellAddressCircuit CellAddressPhysical Packing.Directory BorderVNP.Cube
open Cube.Physical Cube.MeanChoice Cube.LabelIndex
open Cube.NativeIntervals Cube.HostScatter TeamContraction.JointHeader LocalRow CubeHeaderInstall
open scoped Classical

variable {D s n d k b w : ℕ} {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (a : CubeArena.Layout) (dir : Directory.Layout) (N : Network D P bits) (cell : N.Site → Fin a.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin a.cables) (portID : P ↪ Fin n)
    (F : Fields s a.cables n a.cells d k b σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (wordFit : b ≤ w) (positive : 0<a.cells)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ j,bits (live j)=dir.block) (bounds : dir.DestinationBounds)
    (pub : Arg → Word w) (base origin gap : ℕ)
    {pp lp : ℕ → ℕ × ℕ} {R X frame : ℕ} (word : Broadcast a.n a.header.d a.header.cap)
    {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration a.n a.header.d} {group : Fin a.header.d → Fin (R+1)}
    {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame} {guess : ℕ → Bool}
    {mac : TeamOpcode.Macros w 8} {reg : Bank w} {mem : Memory w} {I : Type} [Fintype I]
    {host : I → Fin a.cells} {key : I ↪ ℕ} {amount : I → ℕ} {A : Type} {dest : A → Fin a.cells} {size : A → ℕ}
    (site : SignedPrep.CandidateSite (X:=X) a dir pp lp word owner decl group frame base pins fields f guess pub mac reg mem
      host key amount N cell dest size)

local_atom "before" => site.geometry
local_atom "mid" => site.middle

local_atom "head" => (pub 0).val
local_atom "pr" => privateLayout head origin a.cables a.cells dir.entries dir.description gap
local_atom "tables" => bases origin a.cables a.cells dir.entries
local_atom "rawPlace" => ISA.placement (readings mid) (pr).raw
local_atom "livePlace" => ISA.placement (readings mid) (tables).livePairs
local_atom "rows" => dir.directory rawPlace livePlace
local_atom "published" => readings (ISA.publish mid head base rows)
local_atom "geometry" => LabelIndex.layout head published
local_atom "list" => NativeDemands.rows N cell edgeID portID dir original live gap
local_atom "recv" => NativeDemands.receiver N cell edgeID portID dir original live gap bounds

local_atom "il" => signedChooserLayout a head origin
local_atom "sizes" => (fun i : Fin (list).length => list[i.val].width)

include net ids wireFit hk wordFit positive liveWidth in
/-- Read back the very interval pass in the selected header receipt. The
public reference rows and the native private-pair array may have different
unused entries, so only their populated directory lists are transported. -/
theorem candidate_interval_rows
    (common : dir.directory pp lp=NativeDemands.rows N cell edgeID portID dir original live gap)
    {J : Type} [Fintype J] {owner' : J → Fin a.cells} {key' : J ↪ ℕ} {width' : J → ℕ}
    (writer : SlottedWriter a dir rawPlace livePlace pins pub mid base owner' key' width')
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings before))
    (placed : (pr).Image (readings before) dir.entries (readings mid)) (fit : (pr).Fits w (readings before))
    (hdr : Header head origin a.cables a.cells dir.entries (readings before))
    (scratch : base+7*dir.candidates ≤ origin) (originFit : origin<2^w)
    (teams : dir.teams≤2^w) (procs : dir.processors≤2^w) (fieldsFit : dir.fields≤2^w) (lit : dir.literal<2^w)
    (cells : a.cells≤2^w) (stride : a.cellStride≤2^w) (below : origin+3*a.cables≤a.header.header) :
    let lab := meanPackedLabel N cell recv sizes (List.finRange a.cells) a.n a.header.d (Nat.zero_lt_of_lt site.input.alphabet)
    ∃ m : Memory w, (il).Image (readings m) (il).count (readings site.receipt.labeling.val.2.2) ∧
      (il).Fits w (readings m) ∧ (il).Fields (readings m) ∧ CableColumns a head il (readings m) ∧
      (∀ z<a.publicBase, readings site.receipt.labeling.val.2.2 z=readings site.published.val.2.2 z) ∧
      ∃ ord : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin a.cables,
        (∀ e, ord (NativeDemands.cableOrder N cell edgeID e)=edgeID e.val) ∧
        PhysicalRows N cell il (readings m) (NativeDemands.cableOrder N cell edgeID) ord Fin.valEmbedding lab
          (productCode a.n a.header.d a.alphabet rfl) := by
  intro lab
  have eqn := common.trans (NativeDemands.rows_eq_native N cell edgeID portID dir original live gap aux siteID F x
    head origin (readings before) (readings mid) net ids wireFit bounds liveWidth img placed fit)
  have pubEq := site.actual.trans (congrArg (ISA.publish mid head base) eqn)
  have room := site.input.commonPlacement eqn
  have scan := Eq.mp (congrArg (fun m : Memory w => Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare)
    site.published.val.2.1 m site.receipt.labeling.val.1 site.receipt.labeling.val.2.1 site.receipt.labeling.val.2.2)
    pubEq) site.receipt.labeling.property
  obtain ⟨m,im,fits,fields₀,space,lower,order,aligned,physical⟩ := signed_published_interval_rows a dir N cell aux siteID
    edgeID portID F x net ids wireFit hk wordFit positive original live liveWidth bounds pub base origin gap before mid
    writer img placed fit hdr scratch originFit teams procs fieldsFit lit cells stride room below scan
  exact ⟨m,im,fits,fields₀,space,fun z hz => (lower z hz).trans (congrArg (fun m => readings m z) pubEq).symm,
    order,aligned,physical⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalDispatchReportPhysicalFrame.lean
section

/-! # Transport of the issued report reads to the processor's frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM SignedTaskArena DiagonalTallyAllocation DiagonalTallyCellReports
open DiagonalTallyCellReports.ReportDirectory FiniteEvaluator FragmentRows TeamContraction
open BorderVNP.Cube Packing.RoutingOutputs Packing.BottomReports

variable {R sites ports w : ℕ} {t : SignedTaskArena.Layout} {u : Fin (R+1)}
    {address base frame : ℕ} {home : Fin sites → Fin t.cube.cells}
local_atom "tbl" => bases address t.cube.cables t.cube.cells sites
local_atom "ctl" => controlsBase address t.cube.cables t.cube.cells sites ports
local_atom "chart" => reportLayout t.before t.after base ctl
  t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop

/-- The original report chart types the row list. The processor scans, writes
and publishes its directory at the frame recorded by the opening run. -/
theorem DispatchReportRows.atPhysicalFrame
    {pub : Arg → Word w} {control middle : Memory w} {payload : Fin sites → ReportBundle}
    {digits : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool}
    {axis : Fin (t.cube.n+1)} {description receiving : ℕ} {directory : List Packing.Directory.Row}
    {after : ℕ → ℕ} {canonical : List (ReportCell chart)}
    (recorded : DispatchReportRows t u (ports:=ports) address base home pub control payload digits axis
      description (readings (Packing.Directory.ISA.publish middle base receiving directory)) after canonical)
    (frameEq : frame=base) :
    let prior := readings (Packing.Directory.ISA.publish middle frame receiving directory)
    let rows := t.controlRows u.val frame (tbl).ends ctl (tbl).livePairs ports
    let bank := fun c => t.cube.cellBank+c*t.cube.cellStride
    let supply := fun c => prior ((tbl).ends+2*t.cube.cables+c)
    let width := fun c => prior ((tbl).livePairs+2*ports+c)
    let selected := sourceCells chart home payload u.val (rows.owner after) bank supply width digits
    let submitted := visitedReportRows rows after (sourceCell chart home payload bank supply width digits)
    PreparedReportInput pub control selected t.after.reportCursor description ∧
      ReportAllocation t.before t.after (t.cube.cellWriter frame ctl axis) chart selected t.after.reportCursor ∧
      PreparedReportInput pub control canonical t.after.reportCursor description ∧
      ReportAllocation t.before t.after (t.cube.cellWriter frame ctl axis) chart canonical t.after.reportCursor ∧
      t.before.tailWidths=(chart).tailWidths ∧
      seedExtras canonical t.after.reportCursor=seedExtras submitted t.after.reportCursor := by
  subst frame
  exact recorded

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end
