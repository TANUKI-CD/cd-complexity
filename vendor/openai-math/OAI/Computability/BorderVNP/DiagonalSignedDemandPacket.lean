-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedSewnTileImage
import OAI.Computability.BorderVNP.PackedBottomGridRowSize
import OAI.Computability.BorderVNP.PackedSewnTileFragments
import OAI.Computability.BorderVNP.PackedInheritedWorkSeedBank
import OAI.Computability.BorderVNP.PackedCompilerFields
import OAI.Computability.BorderVNP.DiagonalIssuedOriginImage
import OAI.Computability.BorderVNP.PackedSewnRecordCost
import OAI.Computability.BorderVNP.PackedNativeDemandDestination
import OAI.Computability.BorderVNP.PackedNativeDemandCableCast
import OAI.Computability.BorderVNP.DiagonalNativeTerminalCell
import OAI.Computability.BorderVNP.PackedBundleGeometryHeaders
import OAI.Computability.BorderVNP.PackedSewnWireRoute
import OAI.Computability.BorderVNP.PackedNativeDemandRows
import OAI.Computability.BorderVNP.FragmentRowsState
import OAI.Computability.BorderVNP.CellPacketGeometrySiteOrder
import OAI.Computability.BorderVNP.CellPacketGeometrySiteSort
import OAI.Computability.BorderVNP.DiagonalExternalSewVolume
import OAI.Computability.BorderVNP.DiagonalPhysicalMeanOwner
import OAI.Computability.BorderVNP.DiagonalTallyCountChecked
import OAI.Computability.BorderVNP.PackedFieldBoundSites
import OAI.Computability.BorderVNP.PackedHistoryNormalizedRAM
import OAI.Computability.BorderVNP.FiniteSewnFieldCopyCover

-- OAI/Computability/BorderVNP/PackedSewnTileOwners.lean
section

/-! # Each enabled retained-port fragment belongs to a real old site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Fragment.Tile CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
set_option quotPrecheck false

variable {D R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
local notation "g" => blockWidth (r*n) V
local notation "w₀" => G.program.length+t
local notation "lane" => groupedLane G V hV groups copies count
include hV in
private theorem tile_room : r*(2*w₀+R*link) ≤ V*g := gridRoom G hV
local notation "room" => tile_room G hV
local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h)) (fun _ : FreeBlock R V => g) (BlockHosts.groupOwner (N := FineView.layout N lane) (V := V) h)
local notation "tm" => teamBlocks groups copies count
local notation "params" => (⟨R,r,w₀,link,g,V⟩ : FieldExport.Params)
variable (oldEdge : N.Edge ↪ Fin old) (oldPort : (Fin groups × Fin V) ↪ Fin (groups*V))
local notation "edge" => FieldExport.mergedEdges params (⟨hg,small,room⟩ : (params).Valid) oldEdge
local notation "port" => (finProdFinEquiv : FreeBlock R V ≃ Fin ((R+1)*V)).toEmbedding

variable {σ : Type*} {W : ℕ} (f : Inputs σ (groups*V) (old+4*(R+1)*V) ((R+1)*V) W)
    (x : σ → Bool) (owner : N.Site → ℕ)

variable [Fintype σ]
local notation "y" => (frame f (slot count old hg small room)).eval x

/-- Decode the copy, tile and six-slot address of each active old port operand. Its
assigned site is the attachment of that original tile, including linked and clamped lanes. -/
theorem tile_owners (cols : TileColumns G hV count N h hg small oldEdge oldPort f x owner)
    (oldFit : ∀ v, incoming N v < 2^W) (newFit : ∀ v, incoming out v < 2^W) :
    ∀ p ∈ Fragment.list y, ∃ v, p.site = owner v := by
  intro p hp
  obtain ⟨j,live,rfl⟩ := Fragment.exists_slot_of_mem hp
  obtain ⟨⟨team,tile,j⟩,rfl⟩ := (ordinal R V).surjective j
  obtain ⟨⟨group,i⟩,rfl⟩ := (tm).symm.surjective team
  let v := N.attach (group,tile)
  let a : Attached N v := ⟨(group,tile),rfl⟩
  let key := ordinal R V ((tm).symm (group,i),tile,j)
  let runs := TileRuns.runs (r:=r) (w:=w₀) ((tm).symm (group,i)) tile.val hg small
  let operand := item count ((tm).symm (group,i)) tile old hg small room
  let read (a : Fin (R+1) × Fin V × Fin 6) :=
    ((TileRuns.runs (r:=r) (w:=w₀) a.1 a.2.1.val hg small)[a.2.2.val]?).map (item count a.1 a.2.1 old hg small room)
  have sl : slot count old hg small room key = runs[j.val]?.map operand :=
    congrArg read ((ordinal R V).symm_apply_apply ((tm).symm (group,i),tile,j))
  have enabled := (active_iff f (slot count old hg small room) x key).mp live
  obtain ⟨row,hit,positive⟩ := enabled
  rw [sl] at hit
  cases get : runs[j.val]? with
  | none => simp [get] at hit
  | some q =>
    have eq : operand q = row := by simpa [get] using hit
    subst row
    change 0 < q.width at positive
    have fit := tileItem_fits G hV count N h hg small oldEdge oldPort f x owner v a i cols q positive (oldFit v) (newFit v)
    have read := (parse_eq f (slot count old hg small room) x (by rw [sl,get]; rfl) fit).trans
      (tileItem_parsed G hV count N h hg small oldEdge oldPort f x owner v a i cols q positive)
    exact ⟨v,congrArg Fragment.Parsed.site read⟩

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnPhysicalOperands.lean
section

/-! # The full physical source frame of the exterior-sewn verifier -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField

open Crossing Inherited Diagonal.ExternalSew

/-- Identical named old-port rows induce the same complete pulled-back source map after
changing the presentation of their finite capacity. -/
theorem sewnRead_ports {D : ℕ} {A P U Free Cable : Type} [Fintype A] [Fintype P] [Fintype U] [Fintype Cable]
    {bits : A → ℕ} (N : Network D A bits) (lane : P ↪ Σ a, Fin (bits a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (free : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (free f).1 = B.layout.attach f)
    {ae ap aq be bp : ℕ} (oldEdge : N.Edge ↪ Fin ae) (before : A ↪ Fin ap) (other : A ↪ Fin aq)
    (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp) (capacity : ap=aq)
    (same : ∀ z, (before z).val=(other z).val) (v : N.Site) :
    sewnRead N lane B gw free owner aligned oldEdge before edge port v =
      sewnRead N lane B gw free owner aligned oldEdge other edge port v := by
  subst aq
  obtain rfl : before=other := DFunLike.ext _ _ fun z => Fin.ext (same z)
  rfl

end Packing.SewnField

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Fragment.Tile CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
set_option quotPrecheck false

variable {D R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
local notation "g" => blockWidth (r*n) V
local notation "w₀" => G.program.length+t
local notation "lane" => groupedLane G V hV groups copies count
open private tile_room from OAI.Computability.BorderVNP.PackedSewnTileImage
local notation "room" => tile_room G hV
local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h)) (fun _ : FreeBlock R V => g) (BlockHosts.groupOwner (N := FineView.layout N lane) (V := V) h)
local notation "tm" => teamBlocks groups copies count
local notation "params" => (⟨R,r,w₀,link,g,V⟩ : FieldExport.Params)
variable (oldEdge : N.Edge ↪ Fin old) (oldPort : (Fin groups × Fin V) ↪ Fin (groups*V))
local notation "edge" => FieldExport.mergedEdges params (⟨hg,small,room⟩ : (params).Valid) oldEdge
local notation "port" => (finProdFinEquiv : FreeBlock R V ≃ Fin ((R+1)*V)).toEmbedding

variable {σ : Type} [Fintype σ] {s C k w : ℕ} (F : Fields s old (groups*V) C w k w σ)
    (name : ℕ → ℕ → ℕ) (present : Fin old → σ)
local notation "B" => FieldExport.fields F params name
local notation "tileRows" => Fragment.Tile.slot count old hg small room
local notation "cables" => WireFragments.sewnFrame F params name present
local notation "tiles" => Fragment.Tile.physicalFrame F B Sum.inl id le_rfl (Sum.inr false) tileRows

/-- The actual two-pass raw operand source on the common old and sewn field pins. Its
shape depends on the public geometry and copy counts, before any slot valuation. -/
noncomputable def physicalOperands : Frame (σ ⊕ Bool) (Fragment.Pin (2*old + 6*(R+1)*V) w) :=
  Fragment.joinFrame cables tiles

local notation "raw" => physicalOperands G hV count hg small F name present
variable (siteID : N.Site ↪ Fin s) (x : σ ⊕ Bool → Bool)
local notation "key" => fun v => (F.sites (siteID v)).val
local notation "read₀" => sewnRead N lane h.bundle (fun _ : FreeBlock R V => g) (freeLane hg room)
    h.groupOwner (h.groupAligned hg room) oldEdge oldPort edge port

/-- The literal joined operand frame covers the true sewn partial map at every old host.
Every original lane has exactly one row occurrence, and every emitted row has a real
host. Both source passes read the same actual old and post-sew directory fields. -/
theorem physicalOperands_image (zero : x (.inr false) = false)
    (rowMajor : ∀ p, oldPort p=finProdFinEquiv p)
    (before : Views.EndpointData N F siteID oldEdge oldPort (x ∘ Sum.inl))
    (after : Views.EndpointData out B siteID edge port x)
    (occupied : ∀ i, x (.inl (present i)) = true ↔ i ∈ Set.range oldEdge)
    (oldFit : ∀ v, incoming N v < 2^w) (newFit : ∀ v, incoming out v < 2^w) :
    let xs := Fragment.list ((raw).eval x)
    (∀ p ∈ xs, ∃ v, p.site=(key) v) ∧ ∀ v, Covers (Fragment.siteRuns ((key) v) xs) (read₀ v) ∧
      Fragment.UniqueCover (incoming N v) (Fragment.siteRuns ((key) v) xs) := by
  intro xs
  let valid : (params).Valid := ⟨hg,small,room⟩
  have fields := TileColumns.of_physical G hV count N h hg small oldEdge oldPort F B Sum.inl id le_rfl (.inr false)
    x siteID siteID zero rowMajor before after oldFit newFit
  constructor
  · apply Fragment.joinFrame_owners cables tiles x key
    · exact WireFragments.owners_of_sewn N siteID oldEdge F params name present valid lane h x after
    · rw [physicalFrame_eval F B Sum.inl id le_rfl (.inr false) tileRows x]
      exact tile_owners G hV count N h hg small oldEdge oldPort _ _ key fields oldFit newFit
  · intro v
    apply joined_source_image G hV count N h hg oldEdge oldPort edge port v small cables tiles x ((key) v)
    · have wires := WireFragments.sewn_siteRuns N siteID oldEdge oldPort F params name present valid lane h x before after
        oldFit newFit occupied v Finset.univ.toList Finset.univ.nodup_toList (by simp)
      rw [List.filter_map]
      exact wires
    · exact physicalTile_siteRuns G hV count N h hg small oldEdge oldPort F B Sum.inl id le_rfl (.inr false)
        x siteID siteID zero rowMajor before after oldFit newFit v

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnGridTerminal.lean
section

/-! # The public terminal tape of the genuinely sewn grid

Both physical operand passes, sorting and coalescing, work/extent lookups,
and the saved chronological tape are evaluated on the two actual terminal
banks. The old evaluator may index its grouped ports by an equivalent finite
capacity. Numeric port names determine exactly the same lane order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited FrozenTape TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

variable {D R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies=R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
local notation "g" => blockWidth (r*n) V
local notation "lane" => groupedLane G V hV groups copies count
local notation "params" => (⟨R,r,G.program.length+t,link,g,V⟩ : FieldExport.Params)
local notation "room" => gridRoom G hV
local notation "out" => FieldExport.finalLayout params h
local notation "rowPort" => (finProdFinEquiv : Fin groups × Fin V ≃ Fin (groups*V)).toEmbedding
local notation "port" => (finProdFinEquiv : FreeBlock R V ≃ Fin ((R+1)*V)).toEmbedding

variable {σ Geo : Type} [Fintype σ] [Fintype Geo] {s C k w : ℕ}
    (F : Fields s old (groups*V) C w k w σ) (name : ℕ → ℕ → ℕ) (present : Fin old → σ)
    (S : Format) (siteID : N.Site ↪ Fin s) (oldEdge : N.Edge ↪ Fin old)
    {a : ℕ} (oldPort : (Fin groups × Fin V) ↪ Fin a) (progs : Site.Programs N)
local notation "edge" => FieldExport.mergedEdges params (⟨hg,small,room⟩ : (params).Valid) oldEdge
local notation "B" => FieldExport.fields F params name
local notation "raw" => physicalOperands G hV count hg small F name present
local notation "key" => (siteID.trans F.sites).trans Fin.valEmbedding
local notation "restored" => sewnPrograms N lane h.bundle (fun _ : FreeBlock R V => g) (freeLane hg room)
    h.groupOwner (h.groupAligned hg room) oldEdge oldPort edge port progs

/-- The physically compiled chronological history on the exact field names and the
actual private old input order, after restoration of all closed, live and padding lanes. -/
theorem terminal_joint_image (x : σ ⊕ Bool → Bool) (y : S.Output Geo s w w → Bool)
    (zero : x (.inr false)=false) (capacity : groups*V=a) (same : ∀ p, (finProdFinEquiv p).val=(oldPort p).val)
    (previous : Views.EndpointData N F siteID oldEdge rowPort (x ∘ Sum.inl))
    (post : Views.EndpointData out B siteID edge port x)
    (occupied : ∀ i, x (.inl (present i)) = true ↔ i ∈ Set.range oldEdge)
    (history : S.schema.Image (fun z => y (.inr z)) key (fun v => (progs v).program))
    (widths : ∀ v b, value (fun j => y (.inl (.inr (siteID v,b,j)))) =
      if b then (progs v).program.size else (progs v).program.work)
    (fit : ∀ v, (progs v).program.size + incoming out v < 2^w) (one : 1 < 2^w) :
    (S.schema.append (Sewn.schema (2*old+6*(R+1)*V) w)).Image
      ((Sewn.terminalHistory S F.sites raw).eval (Sum.elim x y)) key (fun v => ((restored) v).program) := by
  have oldFit (v) : incoming N v < 2^w := by
    have b := fit v
    change (progs v).program.work + (progs v).program.incoming + incoming out v < 2^w at b
    rw [(progs v).size] at b
    omega
  have newFit (v) : incoming out v < 2^w := (Nat.le_add_left _ _).trans_lt (fit v)
  have real := physicalOperands_image G hV count N h hg small oldEdge rowPort F name present siteID x zero
    (fun _ => rfl) previous post occupied oldFit newFit
  let source := sewnRead N lane h.bundle (fun _ : FreeBlock R V => g) (freeLane hg room) h.groupOwner
    (h.groupAligned hg room) oldEdge oldPort edge port
  have castRead (v) := sewnRead_ports N lane h.bundle (fun _ : FreeBlock R V => g) (freeLane hg room) h.groupOwner
    (h.groupAligned hg room) oldEdge rowPort oldPort edge port capacity same v
  let readOld := fun v => source v ∘ Fin.cast (progs v).size
  apply Sewn.terminalHistory_image S F.sites raw siteID (fun v => (progs v).program) (incoming out)
    readOld x y history real.1 _ _ widths fit one
  · intro v
    have cov := (real.2 v).1
    rw [castRead v] at cov
    let actual := Fragment.siteRuns ((F.sites (siteID v)).val) (Fragment.list ((raw).eval x))
    have lift {a b : ℕ} (h : a=b) (f : Fin b → Option (Fin (incoming out v))) (ok : Covers actual f) :
        Covers actual (f ∘ Fin.cast h) := by subst b; exact ok
    exact lift (progs v).size (source v) cov
  · intro v
    rw [(progs v).size]
    exact (real.2 v).2

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnPhysicalOperandCost.lean
section

/-! # The gate and slot charge of both physical exterior operand passes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Fragment.Tile CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
set_option quotPrecheck false

variable {R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
local notation "g" => blockWidth (r*n) V
local notation "w₀" => G.program.length+t
open private tile_room from OAI.Computability.BorderVNP.PackedSewnTileImage
local notation "room" => tile_room G hV
local notation "params" => (⟨R,r,w₀,link,g,V⟩ : FieldExport.Params)

variable {σ : Type} [Fintype σ] {s C k w : ℕ} (F : Fields s old (groups*V) C w k w σ)
    (name : ℕ → ℕ → ℕ) (present : Fin old → σ)
local notation "B" => FieldExport.fields F params name
local notation "tileRows" => Fragment.Tile.slot count old hg small room

/-- Both the retained cable ends and all six candidate tile fragments fit in the single
post-sew physical row-count budget, including zero-width and unused slots. -/
theorem physicalOperands_slots {s old teams tiles n A : ℕ}
    (after : 1 + CellAddressCircuit.count s (old+4*teams*tiles) n s ≤ A) :
    2*old+6*teams*tiles ≤ A := by
  unfold CellAddressCircuit.count at after
  rw [Nat.mul_assoc 4] at after
  rw [Nat.mul_assoc 6]
  omega

/-- The entire raw source of the exterior emitter has linear row cost and a cubic word
factor, including all four true endpoint scans and all positive or padded row tests. -/
theorem physicalOperands_cubic {A W : ℕ}
    (before : 1+CellAddressCircuit.count s old (groups*V) s ≤ A)
    (after : 1+CellAddressCircuit.count s (old+4*(R+1)*V) ((R+1)*V) s ≤ A)
    (width : w ≤ W) (depth : Nat.clog 2 A ≤ W) :
    (physicalOperands G hV count hg small F name present).size ≤ 13300*A*(W+1)^3 := by
  have oldCost := WireFragments.frame_cubic F B Sum.inl present (WireFragments.retainedRow old (params).slots)
    before after width depth
  have newCost := Fragment.Tile.physicalFrame_cubic F B Sum.inl id le_rfl (.inr false) tileRows before after
    (Fragment.Tile.physical_slot_capacity after) width width depth
  rw [physicalOperands,Fragment.joinFrame_size]
  exact (Nat.add_le_add oldCost newCost).trans_eq (by ring)

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnPhysicalHistoryCost.lean
section

/-! # Charged chronological source of the signed terminal emitter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open SewnField VPVNP.VerifierNetwork
open private rawFrame oldAmount earlier from OAI.Computability.BorderVNP.PackedInheritedWorkSeedBank

/-- The saved chronological rows and the previous per-site widths are projections
of the installed terminal state. Only the raw fragments and the new sewing rows
add gates when these two banks are joined. -/
theorem terminalHistory_cubic {Z Geo : Type} [Fintype Z] [Fintype Geo] {s n w rows W : ℕ}
    (previous : Format) (code : Fin s ↪ Fin (2^w)) (raw : Frame Z (Fragment.Pin n w))
    (fit : s+n+1 ≤ rows) (indexWidth : Nat.clog 2 rows ≤ W) (wordWidth : w ≤ W) :
    (terminalHistory (Geo:=Geo) previous code raw).size ≤ raw.size+27000*rows*(W+1)^3 := by
  simpa only [terminalHistory,complete_size,earlier,Frame.initial_size,Nat.zero_add,rawFrame,
    Frame.subst_size] using tape_cubic code (rawFrame (Geo:=Geo) previous raw) (oldAmount previous) fit indexWidth wordWidth

end Packing.Inherited.FrozenTape.Sewn

namespace Packing.SewnField.Grid

open Crossing Inherited FrozenTape TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open CellAddressCircuit VPVNP.VerifierNetwork Shortening.PublicCapacity PackedHistoryCircuit.Normalized.SelectedSchedule

variable {R r t pins link inner n V groups copies : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
    {σ Geo : Type} [Fintype σ] [Fintype Geo] (shape : Shape) {C k w W : ℕ}
    (F : Fields shape.sites shape.edges (groups*V) C w k w σ) (name : ℕ → ℕ → ℕ)
    (present : Fin shape.edges → σ) (previous : Format) (original : ℕ)

/-- Cost in the actual routing rectangle of the old-cable pass, the six
team/tile fragment slots, their stable merge and the appended chronological
records consumed by the signed terminal packet. -/
theorem terminal_physical_history_cubic (hw : w≤W)
    (logs : Nat.clog 2 (routingRows shape C original ((R+1)*V)) ≤ W) :
    let raw := physicalOperands G hV count hg small F name present
    (Sewn.terminalHistory (Geo:=Geo) previous F.sites raw).size ≤
      1463400*routingRows shape C original ((R+1)*V)*(W+1)^3 := by
  intro raw
  let rows := routingRows shape C original ((R+1)*V)
  have mult : 0 < copies := by
    by_contra! no
    rw [show copies = 0 by omega,Nat.mul_zero] at count
    omega
  have ports : groups*V ≤ (R+1)*V := Nat.mul_le_mul_right V
    ((Nat.le_mul_of_pos_right groups mult).trans_eq count)
  have before : 1+CellAddressCircuit.count shape.sites shape.edges (groups*V) shape.sites ≤ 4*rows := by
    dsimp only [rows,routingRows,CellAddressCircuit.count]
    omega
  have after : 1+CellAddressCircuit.count shape.sites (shape.edges+4*(R+1)*V) ((R+1)*V) shape.sites ≤ 4*rows := by
    dsimp only [rows,routingRows,CellAddressCircuit.count]
    rw [Nat.mul_assoc 4]
    omega
  have addr : Nat.clog 2 (4*rows) ≤ W+2 := by
    apply Nat.clog_le_of_le_pow
    have bound := (Nat.le_pow_clog (by decide : 1<2) rows).trans (Nat.pow_le_pow_right (by decide) logs)
    simpa only [pow_add,pow_two,Nat.reduceMul,Nat.mul_comm 4] using Nat.mul_le_mul_left 4 bound
  have fragment := physicalOperands_cubic G hV count hg small F name present before after (by omega : w ≤ W+2) addr
  have compare : (W+2+1)^3 ≤ 27*(W+1)^3 :=
    (Nat.pow_le_pow_left (by omega : W+2+1≤3*(W+1)) 3).trans_eq (by ring)
  have frag : raw.size ≤ 1436400*rows*(W+1)^3 :=
    fragment.trans ((Nat.mul_le_mul_left (13300*(4*rows)) compare).trans_eq (by ring))
  have tape := Sewn.terminalHistory_cubic (Geo:=Geo) previous F.sites raw
    (Sewn.fragment_slots_le shape C original R V) logs hw
  exact tape.trans ((Nat.add_le_add_right frag _).trans_eq (by change _ = 1463400*rows*(W+1)^3; ring))

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalStagedHistorySource.lean
section

/-! # The real post-sewing chronological source on the final staging bus -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Packing Packing.Inherited Packing.Inherited.FrozenTape Packing.CellAddressCircuit VPVNP.VerifierNetwork
open private oldWire staged_old from OAI.Computability.BorderVNP.PackedNativeDemandDestination

variable {Z H Out Γ : Type} [Fintype Z] [Fintype H] [Fintype Out] [Fintype Γ]
    {s w : ℕ} (history : Frame ((Z ⊕ Bool) ⊕ H) Out)

/-- Read the original geometry and the retained history while the same input
also exposes the newly computed post-sewing site extent. -/
noncomputable def stagedHistory : Frame (StagedWires Z s w ⊕ H) Out :=
  history.subst (Frame.initial (Sum.map oldWire id))

@[simp] theorem stagedHistory_size :
    (stagedHistory (s:=s) (w:=w) history).size = history.size := by
  simp [stagedHistory]

/-- The projected chronological bank reads exactly its original shared
inputs on every execution of the actual new-extent computation. -/
theorem stagedHistory_eval {m n C d k : ℕ} (F : Fields s m n C d k w (Z ⊕ Bool))
    (source : Frame Γ (Z ⊕ Bool)) (x : Γ → Bool) (h : H → Bool) :
    (stagedHistory history).eval (Sum.elim ((stagedSource F source).eval x) h) =
      history.eval (Sum.elim (source.eval x) h) := by
  funext o
  simp only [stagedHistory,Frame.subst_eval]
  congr 1
  funext z
  rcases z with z | z
  · exact (Frame.initial_eval ..).trans (staged_old F source x z)
  · exact Frame.initial_eval ..

end PackedHistoryCircuit.TerminalCells

namespace Packing.SewnField.Grid

open Crossing Inherited FrozenTape TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open CellAddressCircuit VPVNP.VerifierNetwork Shortening.PublicCapacity PackedHistoryCircuit.Normalized.SelectedSchedule
open PackedHistoryCircuit.TerminalCells

variable {R r t pins link inner n V groups copies : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
    {σ Geo : Type} [Fintype σ] [Fintype Geo] (shape : Shape) {C k w W : ℕ}
    (F : Fields shape.sites shape.edges (groups*V) C w k w σ) (name : ℕ → ℕ → ℕ)
    (present : Fin shape.edges → σ) (previous : Format) (original : ℕ)

/-- The actual history input for the signed packet on the staged bus. Both
the old-cable and team/tile operands have already been included in this bound. -/
theorem staged_physical_history_cubic (hw : w≤W)
    (logs : Nat.clog 2 (routingRows shape C original ((R+1)*V)) ≤ W) :
    let raw := physicalOperands G hV count hg small F name present
    let old := Sewn.terminalHistory (Geo:=Geo) previous F.sites raw
    (stagedHistory (s:=shape.sites) (w:=w) old).size ≤
      1463400*routingRows shape C original ((R+1)*V)*(W+1)^3 := by
  simpa only [stagedHistory_size] using
    terminal_physical_history_cubic (Geo:=Geo) G hV count hg small shape F name present previous original hw logs

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalStagedSewnImage.lean
section

/-! # Chronological site readback on the same staged bus as the signed packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited FrozenTape TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork PackedHistoryCircuit.TerminalCells
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

variable {D R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies=R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
local notation "g" => blockWidth (r*n) V
local notation "lane" => groupedLane G V hV groups copies count
local notation "params" => (⟨R,r,G.program.length+t,link,g,V⟩ : FieldExport.Params)
local notation "room" => gridRoom G hV
local notation "out" => FieldExport.finalLayout params h
local notation "rowPort" => (finProdFinEquiv : Fin groups × Fin V ≃ Fin (groups*V)).toEmbedding
local notation "port" => (finProdFinEquiv : FreeBlock R V ≃ Fin ((R+1)*V)).toEmbedding

variable {σ Geo : Type} [Fintype σ] [Fintype Geo] {s C k w : ℕ}
    (F : Fields s old (groups*V) C w k w σ) (name : ℕ → ℕ → ℕ) (present : Fin old → σ)
    (S : Format) (siteID : N.Site ↪ Fin s) (oldEdge : N.Edge ↪ Fin old)
    {a : ℕ} (oldPort : (Fin groups × Fin V) ↪ Fin a) (progs : Site.Programs N)
local notation "edge" => FieldExport.mergedEdges params (⟨hg,small,room⟩ : (params).Valid) oldEdge
local notation "B" => FieldExport.fields F params name
local notation "raw" => physicalOperands G hV count hg small F name present
local notation "key" => (siteID.trans F.sites).trans Fin.valEmbedding
local notation "restored" => sewnPrograms N lane h.bundle (fun _ : FreeBlock R V => g) (freeLane hg room)
    h.groupOwner (h.groupAligned hg room) oldEdge oldPort edge port progs

/-- The final signed emitter reads its genuine post-sewing chronological tape on
the bus with the new per-site extents. The public fragment compiler still reads
the old geometry columns and their real occupation bits on this bus. -/
theorem staged_terminal_joint_image {Γ : Type} [Fintype Γ] (src : Frame Γ (σ ⊕ Bool)) (input : Γ → Bool) (y : S.Output Geo s w w → Bool)
    (zero : src.eval input (.inr false)=false) (capacity : groups*V=a) (same : ∀ p, (finProdFinEquiv p).val=(oldPort p).val)
    (previous : Views.EndpointData N F siteID oldEdge rowPort (src.eval input ∘ Sum.inl))
    (post : Views.EndpointData out B siteID edge port (src.eval input))
    (occupied : ∀ i, src.eval input (.inl (present i)) = true ↔ i ∈ Set.range oldEdge)
    (history : S.schema.Image (fun z => y (.inr z)) key (fun v => (progs v).program))
    (widths : ∀ v b, value (fun j => y (.inl (.inr (siteID v,b,j)))) =
      if b then (progs v).program.size else (progs v).program.work)
    (fit : ∀ v, (progs v).program.size + incoming out v < 2^w) (one : 1 < 2^w) :
    (S.schema.append (Sewn.schema (2*old+6*(R+1)*V) w)).Image
      ((stagedHistory (Sewn.terminalHistory S F.sites raw)).eval (Sum.elim ((stagedSource B src).eval input) y)) key (fun v => ((restored) v).program) := by
  rw [stagedHistory_eval (Sewn.terminalHistory S F.sites raw) B src input y]
  exact terminal_joint_image G hV count N h hg small F name present S siteID oldEdge oldPort progs
    (src.eval input) y zero capacity same previous post occupied history widths fit one

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalSignedGridSourceCost.lean
section

/-! # The three physical input costs of the staged signed terminal packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Cover Cover.AddressCircuit Crossing Packing Packing.Inherited Packing.SewnField
open Packing.CellAddressCircuit Packing.Inherited.FrozenTape TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Shortening.PublicCapacity VPVNP.VerifierNetwork PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5200

variable {I X Geo Move : Type} [Fintype I] [Fintype X] [Fintype Geo] [Fintype Move]
    {R r t pins link inner n tiles groups copies : ℕ} {Edge : Type}
    (G : Wiring R r t pins link inner n Edge) (htiles : 0 < tiles) (mult : groups*copies=R+1)
    (hg : 0<blockWidth (r*n) tiles) (small : blockWidth (r*n) tiles ≤ link)
    (shape : Shape) {q d C b w J reserve : ℕ} (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C)
    (cf : C ≤ 2^b) (fmt : Format) (read : RouteRows.Pins Move q (d+1) shape.sites shape.edges w → Geo)
    (vf : shape.sites ≤ 2^w) (host width : Fin (groups*tiles) → ℕ) (mark : ℕ → ℕ → ℕ)

local notation "live" => (R+1)*tiles
local notation "p" => (⟨R,r,G.program.length+t,link,blockWidth (r*n) tiles,tiles⟩ : FieldExport.Params)
local notation3 (prettyPrint := false) "F" => TerminalCells.fields (Move:=Move) (q:=q) (d:=d) (E:=shape.edges)
  vf cf host width
local notation3 (prettyPrint := false) "B" => FieldExport.fields F p mark
local notation3 (prettyPrint := false) "primary" => frozenPrimary (X:=X) (reserve:=reserve) enum number cf fmt read
local notation3 (prettyPrint := false) "source" => stagedSource B (FieldExport.withSewnFields primary)
local notation3 (prettyPrint := false) "saved" => Retained.Terminal.saved (X:=X) (reserve:=reserve) (Geo:=Geo)
  (a:=shape.sites) (w:=w) (d:=w) fmt

variable (present : Fin shape.edges → Wires Move q d shape.sites shape.edges w b)
local notation3 (prettyPrint := false) "raw" => Grid.physicalOperands G htiles mult hg small F mark present
local notation3 (prettyPrint := false) "past" => stagedHistory (s:=shape.sites) (w:=w)
  (Sewn.terminalHistory (Geo:=Geo) fmt (F).sites raw)

omit [Fintype I] in
/-- The signed packet counts the real scanned site extents, retained bus,
and both exterior-fragment passes at the same physical grid dimensions.
Together they are linear in the actual routing rectangle at fixed word width. -/
theorem signedGridSource_size {L : ℕ} (key : keyWidth q (d+1) ≤ L) (cells : b ≤ L) (bits : w ≤ L)
    (logs : Nat.clog 2 (routingRows shape C J live) ≤ L) :
    (source).size+(saved).size+(past).size ≤ 1900000*routingRows shape C J live*(L+1)^3 := by
  let rows := routingRows shape C J live
  have base : 1+count shape.sites (shape.edges+(p).slots) live C ≤ rows := by
    change 1+count shape.sites (shape.edges+4*(R+1)*tiles) live C ≤ 1+count shape.sites (shape.edges+4*live) live C+J+live
    rw [Nat.mul_assoc 4]
    omega
  have first := frozen_staged_cost (X:=X) (reserve:=reserve) enum number cf fmt read p vf
    host width mark base key cells bits logs
  have last := Grid.staged_physical_history_cubic (Geo:=Geo) G htiles mult hg small shape F mark present fmt J bits logs
  apply (Nat.add_le_add first last).trans
  change 433004*rows*(L+1)^3+1463400*rows*(L+1)^3 ≤ 1900000*rows*(L+1)^3
  rw [←Nat.add_mul,←Nat.add_mul]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalSignedGridEmitterCost.lean
section

/-! # The complete widened signed packet emitter on its actual frozen grid -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Cover Cover.AddressCircuit Crossing Packing Packing.Inherited Packing.SewnField
open Packing.CellAddressCircuit Packing.Inherited.FrozenTape TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Shortening.PublicCapacity VPVNP.VerifierNetwork PackedHistoryCircuit.Normalized.SelectedSchedule
open GeometryFrameEncoding CellPacketGeometry CellPacketGeometry.LiveWords CellPacketGeometry.History
open CellPacketGeometry.History.Native CellSparse.Packet Packing.RoutingOutputs
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5200

variable {I X Geo Move : Type} [Fintype I] [Fintype X] [Fintype Geo] [Fintype Move]
    {R r t pins link inner n tiles groups copies : ℕ} {Edge : Type}
    (G : Wiring R r t pins link inner n Edge) (htiles : 0 < tiles) (mult : groups*copies=R+1)
    (hg : 0<blockWidth (r*n) tiles) (small : blockWidth (r*n) tiles ≤ link)
    (shape : Shape) {q d C b w J reserve : ℕ} (enum : Fin q ≃ I) (number : (I → Deck (d+1)) ≃ Fin C)
    (cf : C ≤ 2^b) (fmt : Format) (read : RouteRows.Pins Move q (d+1) shape.sites shape.edges w → Geo)
    (vf : shape.sites ≤ 2^w) (host width : Fin (groups*tiles) → ℕ) (mark : ℕ → ℕ → ℕ)

local notation "live" => (R+1)*tiles
local notation "p" => (⟨R,r,G.program.length+t,link,blockWidth (r*n) tiles,tiles⟩ : FieldExport.Params)
local notation3 (prettyPrint := false) "F" => TerminalCells.fields (Move:=Move) (q:=q) (d:=d) (E:=shape.edges)
  vf cf host width
local notation3 (prettyPrint := false) "B" => FieldExport.fields F p mark
local notation3 (prettyPrint := false) "primary" => frozenPrimary (X:=X) (reserve:=reserve) enum number cf fmt read
local notation3 (prettyPrint := false) "source" => stagedSource B (FieldExport.withSewnFields primary)
local notation3 (prettyPrint := false) "saved" => Retained.Terminal.saved (X:=X) (reserve:=reserve) (Geo:=Geo)
  (a:=shape.sites) (w:=w) (d:=w) fmt

variable (present : Fin shape.edges → Wires Move q d shape.sites shape.edges w b)
local notation3 (prettyPrint := false) "raw" => Grid.physicalOperands G htiles mult hg small F mark present
local notation3 (prettyPrint := false) "past" => stagedHistory (s:=shape.sites) (w:=w)
  (Sewn.terminalHistory (Geo:=Geo) fmt (F).sites raw)

variable {L native v cap qa : ℕ} (extend : w ≤ native) (owner : b ≤ native)
    (old : Fin J → Fin shape.sites) (controls : Fin v → Fin (2^native))
    (boxes : Fin shape.sites → List (Source.Box (Fin J))) (arena stride gap desc g digits : ℕ)
    (occupied : Fin (shape.edges+4*(R+1)*tiles) → StagedWires (Wires Move q d shape.sites shape.edges w b) shape.sites w)
    (portUsed : Fin ((R+1)*tiles) → Bool) (valid : StagedWires (Wires Move q d shape.sites shape.edges w b) shape.sites w)

local notation3 (prettyPrint := false) "schema₀" => fmt.schema.append (Sewn.schema (2*shape.edges+6*(R+1)*tiles) w)
local notation3 (prettyPrint := false) "final₀" => FinalTies.tieSchema (shape.edges+(p).slots) live native
local notation3 (prettyPrint := false) "priv₀" => FinalReports.Spare.priv (C:=C) (g:=g) (digits:=digits) (E:=Fin J)
local notation3 (prettyPrint := false) "report₀" => FinalReports.Spare.reports (C:=C) (g:=g) (digits:=digits) (E:=Fin J)
local notation3 (prettyPrint := false) "fields₀" => Fields.widenWidths (stagedFields B) extend (Sum.inr false)
local notation3 (prettyPrint := false) "feed₀" => Terminal.feeds (s:=⟨shape.sites,shape.edges+(p).slots⟩)
  fields₀ occupied portUsed boxes past (SignedFields.liveFrame fields₀ boxes old arena stride gap desc g digits) valid
variable (hs : ∀ j, ((fmt.schema.append (Sewn.schema (2*shape.edges+6*(R+1)*tiles) w)).tags j).length≤cap)
  (hf : ∀ j, ((FinalTies.tieSchema (shape.edges+4*(R+1)*tiles) ((R+1)*tiles) native).tags j).length≤cap)
  (depth : w≤qa) (sites : shape.sites<2^qa) (cells : C<2^b)
  (sw : ∀ j, (fmt.schema.append (Sewn.schema (2*shape.edges+6*(R+1)*tiles) w)).width j≤native)
  (fw : ∀ j, (FinalTies.tieSchema (shape.edges+4*(R+1)*tiles) ((R+1)*tiles) native).width j≤native)
local notation3 (prettyPrint := false) "tpl₀" => template schema₀ final₀ boxes hs hf priv₀ report₀
local notation3 (prettyPrint := false) "items₀" => roster shape.sites schema₀ final₀
variable (base : Fin (roster shape.sites (fmt.schema.append (Sewn.schema (2*shape.edges+6*(R+1)*tiles) w))
    (FinalTies.tieSchema (shape.edges+4*(R+1)*tiles) ((R+1)*tiles) native)).length → Fin (C+1))
  (pointer : Fin J → (template (fmt.schema.append (Sewn.schema (2*shape.edges+6*(R+1)*tiles) w))
    (FinalTies.tieSchema (shape.edges+4*(R+1)*tiles) ((R+1)*tiles) native) boxes hs hf
    (FinalReports.Spare.priv (C:=C) (g:=g) (digits:=digits) (E:=Fin J)) FinalReports.Spare.reports).Fields)
  (pad : (roster shape.sites (fmt.schema.append (Sewn.schema (2*shape.edges+6*(R+1)*tiles) w))
    (FinalTies.tieSchema (shape.edges+4*(R+1)*tiles) ((R+1)*tiles) native)).length < 2^qa) (dest header : ℕ)
local notation3 (prettyPrint := false) "packet₀" => (feed₀).ordered schema₀ final₀ boxes hs hf priv₀ report₀ depth depth
  sites cells sw fw base pointer pad dest header

/-- Cable triples, routing outputs, private site controls and the signed
packet are consecutive blocks of the returned public word array. -/
def signedGridOutputCount (cables cells original liveCount controls packetWords : ℕ) : ℕ :=
  cables*3 + (RoutingOutputs.count cables cells original liveCount +
    ((cells+(original+cells))+(controls+packetWords)))

/-- The single native terminal emission frame. Its routing inputs and saved
initial verifier were fixed before the public histogram word is supplied. -/
noncomputable abbrev signedGridEmitter :
    Frame ((X ⊕ Fin reserve) ⊕ fmt.Output Geo shape.sites w w)
      (Fin (signedGridOutputCount (shape.edges+(p).slots) C J live v (Total (tpl₀).publicDepth (tpl₀).chunkDepth)) × Fin native) :=
  Retained.emitter fields₀ owner old id (Retained.privateControls fields₀ old controls packet₀) source saved

variable (fieldSource : Frame
  (StagedWires (Wires Move q d shape.sites shape.edges w b) shape.sites w ⊕ fmt.Output Geo shape.sites w w)
  (FinalReports.Spare.Field C g digits (Fin J) × Fin native))
local notation3 (prettyPrint := false) "feedAny" => Terminal.feeds (s:=⟨shape.sites,shape.edges+(p).slots⟩)
  fields₀ occupied portUsed boxes past fieldSource valid
local notation3 (prettyPrint := false) "packetAny" => (feedAny).ordered schema₀ final₀ boxes hs hf priv₀ report₀ depth depth
  sites cells sw fw base pointer pad dest header
local notation3 (prettyPrint := false) "reportBudget" => Terminal.ReportFieldBound ⟨shape.sites,shape.edges+(p).slots⟩
  live C J w b native g digits fieldSource.size

/-- Frozen geometry, retained history, and an installed terminal field frame
as one physical array of packet words. -/
noncomputable abbrev reportGridEmitter :
    Frame ((X ⊕ Fin reserve) ⊕ fmt.Output Geo shape.sites w w)
      (Fin (signedGridOutputCount (shape.edges+(p).slots) C J live v (Total (tpl₀).publicDepth (tpl₀).chunkDepth)) × Fin native) :=
  Retained.emitter fields₀ owner old id (Retained.privateControls fields₀ old controls packetAny) source saved

omit [Fintype I] in
/-- All returned gates and bits of a widened frozen grid using a measured
scalar field frame on the selected staged wires. -/
theorem reportGridEmitter_bits (fieldBound : reportBudget) (key : keyWidth q (d+1) ≤ L) (short : w≤L) (bits : native≤L)
    (logs : Nat.clog 2 (routingRows shape C J live) ≤ L)
    (wa : qa≤L) (wp : (tpl₀).publicDepth≤L) (wd : (tpl₀).chunkDepth≤L) (wb : (tpl₀).recordDepth≤L)
    (wh : Nat.clog 2 ((items₀).length+(C+1))≤L) (wl : Nat.clog 2 ((shape.sites+1)+(items₀).length)≤L) :
    let o := Total (tpl₀).publicDepth (tpl₀).chunkDepth
    let output := signedGridOutputCount (shape.edges+(p).slots) C J live v o
    let emit := Retained.emitter fields₀ owner old id (Retained.privateControls fields₀ old controls packetAny) source saved
    emit.size+output*native ≤
      (11920000*routingRows shape C J live+16008100*sourceVolume schema₀ final₀ boxes report₀+v)*(L+1)^3 := by
  intro o output emit
  let rows := routingRows shape C J live
  have same : 1+CellAddressCircuit.count shape.sites (shape.edges+(p).slots) live C+J+live=rows := by
    dsimp only [rows,routingRows,FieldExport.Params.slots]; rw [Nat.mul_assoc 4]
  have cost := retainedReport_bits fields₀ owner old source saved controls schema₀ boxes g digits
    occupied portUsed past valid hs hf depth depth sites cells sw fw base pointer pad dest header fieldSource fieldBound
    ⟨short,owner.trans bits,bits,same ▸ logs⟩ wa wp wd wb wh wl
  have sourceCost := signedGridSource_size (X:=X) (reserve:=reserve) G htiles mult hg small shape enum number cf fmt read
    vf host width mark present key (owner.trans bits) short logs
  change emit.size+output*native ≤ (source).size+(saved).size+(past).size+
    (10020000*(1+CellAddressCircuit.count shape.sites (shape.edges+(p).slots) live C+J+live)+16008100*sourceVolume schema₀ final₀ boxes report₀+v)*(L+1)^3 at cost
  rw [same] at cost
  exact cost.trans ((Nat.add_le_add_right sourceCost _).trans_eq (by dsimp only [rows]; ring))

omit [Fintype I] in
/-- A measured report frame, the retained frozen source and all output words
fit a single fixed multiple of the actual routing row count. -/
theorem reportGridEmitter_charge (fieldBound : reportBudget) (H E A controlsCap : ℕ) (hpos : 1 ≤ H) (nv : native = H^(E+2))
    (key : keyWidth q (d+1) ≤ native) (logs : Nat.clog 2 (routingRows shape C J live) ≤ native)
    (wa : qa ≤ native) (wp : (tpl₀).publicDepth ≤ native) (wd : (tpl₀).chunkDepth ≤ native)
    (wb : (tpl₀).recordDepth ≤ native) (wh : Nat.clog 2 ((items₀).length+(C+1)) ≤ native)
    (wl : Nat.clog 2 ((shape.sites+1)+(items₀).length) ≤ native)
    (volume : sourceVolume schema₀ final₀ boxes report₀ ≤ A*routingRows shape C J live*H^(max 2 (E+2)))
    (controlsFit : v ≤ controlsCap) :
    let output := signedGridOutputCount (shape.edges+(p).slots) C J live v (Total (tpl₀).publicDepth (tpl₀).chunkDepth)
    let emit := Retained.emitter fields₀ owner old id (Retained.privateControls fields₀ old controls packetAny) source saved
    emit.size+output*native ≤ (8*(11920000+16008100*A+controlsCap))*routingRows shape C J live*H^(4*(E+2)) := by
  intro output emit
  have built := reportGridEmitter_bits (X:=X) (reserve:=reserve) G htiles mult hg small shape enum number cf fmt read
    vf host width mark present extend owner old controls boxes g digits occupied portUsed valid
    hs hf depth sites cells sw fw base pointer pad dest header fieldSource fieldBound key extend le_rfl logs wa wp wd wb wh wl
  let rows := routingRows shape C J live
  let vol := sourceVolume schema₀ final₀ boxes report₀
  let u := E+2
  change emit.size+output*native ≤ (11920000*rows+16008100*vol+v)*(native+1)^3 at built
  have xp : max 2 (E+2) = u := max_eq_right (by omega)
  rw [xp] at volume
  have nonzero : 1 ≤ rows := by dsimp only [rows,routingRows]; omega
  have huge : rows ≤ rows*H^u := Nat.le_mul_of_pos_right _ (Nat.pow_pos hpos)
  have ctrl : v ≤ controlsCap*(rows*H^u) := controlsFit.trans (Nat.le_mul_of_pos_right _ (nonzero.trans huge))
  have mass : 11920000*rows+16008100*vol+v ≤ (11920000+16008100*A+controlsCap)*rows*H^u := by
    calc
      _ ≤ 11920000*(rows*H^u)+16008100*(A*rows*H^u)+controlsCap*(rows*H^u) :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ huge) (Nat.mul_le_mul_left _ volume)) ctrl
      _ = _ := by ring
  have room : native+1 ≤ 2*H^u := by
    change native+1 ≤ 2*H^(E+2)
    rw [nv]
    have hpow : 0 < H^(E+2) := Nat.pow_pos hpos
    omega
  refine built.trans ((Nat.mul_le_mul mass (Nat.pow_le_pow_left room 3)).trans_eq ?_)
  change (11920000+16008100*A+controlsCap)*rows*H^u*(2*H^u)^3 =
    (8*(11920000+16008100*A+controlsCap))*rows*H^(4*u)
  rw [mul_pow,←pow_mul,show 4*u=u+u*3 by omega,pow_add]
  ring

omit [Fintype I] in
/-- All gates and output bits of the physically staged signed terminal. The
short tape words, new extents and original pointers share the same emitter
with the stable four-slot routing rows and the full native-width packet. -/
theorem signedGridEmitter_bits (key : keyWidth q (d+1) ≤ L) (short : w≤L) (bits : native≤L)
    (logs : Nat.clog 2 (routingRows shape C J live) ≤ L)
    (wa : qa≤L) (wp : (tpl₀).publicDepth≤L) (wd : (tpl₀).chunkDepth≤L) (wb : (tpl₀).recordDepth≤L)
    (wh : Nat.clog 2 ((items₀).length+(C+1))≤L) (wl : Nat.clog 2 ((shape.sites+1)+(items₀).length)≤L) :
    let o := Total (tpl₀).publicDepth (tpl₀).chunkDepth
    let output := signedGridOutputCount (shape.edges+(p).slots) C J live v o
    let emit := Retained.emitter fields₀ owner old id (Retained.privateControls fields₀ old controls packet₀) source saved
    emit.size+output*native ≤
      (11920000*routingRows shape C J live+16008100*sourceVolume schema₀ final₀ boxes report₀+v)*(L+1)^3 := by
  exact reportGridEmitter_bits (X:=X) (reserve:=reserve) G htiles mult hg small shape enum number cf fmt read
    vf host width mark present extend owner old controls boxes g digits occupied portUsed valid
    hs hf depth sites cells sw fw base pointer pad dest header
    (SignedFields.liveFrame fields₀ boxes old arena stride gap desc g digits)
    (Terminal.signedReportFieldBound (s:=⟨shape.sites,shape.edges+(p).slots⟩) fields₀ boxes old arena stride gap desc g digits)
    key short bits logs wa wp wd wb wh wl

omit [Fintype I] in
/-- The actual emitter and its written bits satisfy the charge used to
reserve the geometry table. The exponent pays for the full native report words
and all three powers of the real gate word width, uniformly in its values. -/
theorem signedGridEmitter_charge (H E A controlsCap : ℕ) (hpos : 1 ≤ H) (nv : native = H^(E+2))
    (key : keyWidth q (d+1) ≤ native) (logs : Nat.clog 2 (routingRows shape C J live) ≤ native)
    (wa : qa ≤ native) (wp : (tpl₀).publicDepth ≤ native) (wd : (tpl₀).chunkDepth ≤ native)
    (wb : (tpl₀).recordDepth ≤ native) (wh : Nat.clog 2 ((items₀).length+(C+1)) ≤ native)
    (wl : Nat.clog 2 ((shape.sites+1)+(items₀).length) ≤ native)
    (volume : sourceVolume schema₀ final₀ boxes report₀ ≤ A*routingRows shape C J live*H^(max 2 (E+2)))
    (controlsFit : v ≤ controlsCap) :
    let output := signedGridOutputCount (shape.edges+(p).slots) C J live v (Total (tpl₀).publicDepth (tpl₀).chunkDepth)
    let emit := Retained.emitter fields₀ owner old id (Retained.privateControls fields₀ old controls packet₀) source saved
    emit.size+output*native ≤ (8*(11920000+16008100*A+controlsCap))*routingRows shape C J live*H^(4*(E+2)) := by
  exact reportGridEmitter_charge (X:=X) (reserve:=reserve) G htiles mult hg small shape enum number cf fmt read
    vf host width mark present extend owner old controls boxes g digits occupied portUsed valid
    hs hf depth sites cells sw fw base pointer pad dest header
    (SignedFields.liveFrame fields₀ boxes old arena stride gap desc g digits)
    (Terminal.signedReportFieldBound (s:=⟨shape.sites,shape.edges+(p).slots⟩) fields₀ boxes old arena stride gap desc g digits)
    H E A controlsCap hpos nv key logs wa wp wd wb wh wl volume controlsFit

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedNativeDemandBundleHeader.lean
section

/-! # Header addresses at an original's attained native private placement -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing Diagonal.ExternalSew CellAddresses CellAddressPhysical CellAddressCircuit BottomReports RoutingISA
open VPVNP.VerifierNetwork
open scoped Classical

variable {D C m n s d k w J : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ)
    (sid : N.Site ↪ Fin s) (edge : N.Edge ↪ Fin m) (port : P ↪ Fin n) (dir : Directory.Layout)
    (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)
    {σ : Type} [Fintype σ] (F : Fields s m n C d k w σ) (x : σ → Bool)
    (net : Represents N cell aux sid edge port F x) (code : ∀ c, (F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)

include net code fit in
/-- The public geometry header uses the very receiving-bank and local work
offset of the original that occurs in the native demand directory. -/
theorem placed_bundle_header (head origin recv bank stride logicalWord : ℕ)
    (before placed after : ℕ → ℕ) (shape : Fin dir.entries → BundleSort.Shape)
    (width : ∀ p, bits (live p) = dir.block)
    (image : Image F (sid ∘ old) (port ∘ live ∘ finProdFinEquiv.symm) x origin before)
    (run : (privateLayout head origin m C dir.entries dir.description gap).Image before dir.entries placed)
    (room : (privateLayout head origin m C dir.entries dir.description gap).Fits logicalWord before)
    (keep : ∀ i : Fin dir.entries, let raw := (bases origin m C dir.entries).privatePairs
      after (raw+2*i.val)=placed (raw+2*i.val) ∧ after (raw+2*i.val+1)=placed (raw+2*i.val+1))
    (banks : ∀ c : Fin C, after (recv+2*c.val+1)=bank+c.val*stride) (j : Fin dir.entries) :
    let l := privateLayout head origin m C dir.entries dir.description gap
    let sh := shape j
    let slot := bank+(cell (old j)).val*stride+(destination N cell edge port dir old live gap (.inl j)).2
    let base := siteBase N cell (cell (old j)) sid aux ⟨old j,rfl⟩
    geometryHeader (Retains.id N) sid F (x:=x) l after recv old j sh.copies sh.fine sh.incoming sh.cap =
      sh.header slot base := by
  intro l sh slot base
  have placement := placed_destination N cell edge port dir old live gap aux sid F x head origin before placed
    net code fit width image run room (.inl j)
  let raw := (bases origin m C dir.entries).privatePairs
  have coords : (placed (raw+j.val*2),placed (raw+j.val*2+1))=
      ((cell (old j)).val,(destination N cell edge port dir old live gap (.inl j)).2) := placement
  rw [Nat.mul_comm j.val 2] at coords
  have hi : after (raw+2*j.val)=(cell (old j)).val := (keep j).1.trans (congrArg Prod.fst coords)
  have lo : after (raw+2*j.val+1)=(destination N cell edge port dir old live gap (.inl j)).2 :=
    (keep j).2.trans (congrArg Prod.snd coords)
  have address : (geometryHeader (Retains.id N) sid F (x:=x) l after recv old j sh.copies sh.fine sh.incoming sh.cap).siteSlot=slot := by
    change after (recv+2*after (raw+2*j.val)+1)+after (raw+2*j.val+1)=_
    rw [hi,lo,banks]
  have offset := geometry_base (Retains.id N) cell aux sid edge port F net fit l after recv old j
    sh.copies sh.fine sh.incoming sh.cap
  exact congrArg₂ sh.header address offset

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnFragmentFields.lean
section

/-! # Physical input shared by the two terminal interval directories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment

open Crossing Inherited CellAddressCircuit Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport

/-- Cable and port pointers on both sides of exterior sewing, evaluated on one actual
Boolean assignment. The incidence counts bound every singleton prefix sum. -/
structure FieldReads {D s m n C d k w : ℕ} {A P σ : Type} [Fintype A] {bits : A → ℕ}
    (L : Network D A bits) (p : Params) (hp : p.Valid) (lane : P ↪ Σ a, Fin (bits a))
    {physical : PublicPort p.R p.processors p.literal p.link ≃ P} (hosts : BlockHosts (FineView.layout L lane) physical p.g)
    (siteID : L.Site ↪ Fin s) (edgeID : L.Edge ↪ Fin m) (portID : A ↪ Fin n)
    (F : Fields s m n C d k w σ) (name : ℕ → ℕ → ℕ) (present : Fin m → σ) (word : σ ⊕ Bool → Bool)
    (extent : L.Site → ℕ) : Prop where
  /-- The constant false input of the combined source. -/
  zero : word (.inr false) = false
  /-- Genuine physical pointers and widths before sewing. -/
  before : Views.EndpointData L F siteID edgeID portID (word ∘ Sum.inl)
  /-- Genuine physical pointers and widths after sewing. -/
  after : Views.EndpointData (finalLayout p hosts) (FieldExport.fields F p name) siteID (mergedEdges p hp edgeID)
    finProdFinEquiv.toEmbedding word
  /-- All original incidence ranges fit in the selected word width. -/
  oldRoom : ∀ v, incoming L v < 2^w
  /-- All final incidence ranges fit in the selected word width. -/
  newRoom : ∀ v, incoming (finalLayout p hosts) v < 2^w
  /-- The whole old private site extent occupies the retained prefix of its new staging bank. -/
  retained : ∀ v, ParseBatchSort.value ((word ∘ Sum.inl) ∘ F.auxWidth (siteID v)) = extent v
  /-- The full post-sewing extent fits the same word width. -/
  stagedRoom : ∀ v, extent v + incoming (finalLayout p hosts) v < 2^w
  /-- A retained physical cable occupies exactly its original stable row. -/
  occupied : ∀ i, word (.inl (present i)) = true ↔ i ∈ Set.range edgeID

end Packing.SewnField.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/FiniteEvaluatorCubeOpenCensus.lean
section

/-! # The physical width of the private description prefix in each receiving cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA
open Directory Directory.PrivateBank
open scoped Classical

variable {D s m n C e k w J A : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {σ : Type*} [Fintype σ]
variable (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n) (F : Fields s m n C e k w σ) {x : σ → Bool}
variable (net : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
variable (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
variable (original : Fin J → N.Site) (live : Fin A → P) (frame origin desc gap : ℕ)
variable {mem : ℕ → ℕ} (image : Image F (siteID ∘ original) (portID ∘ live) x origin mem)
local notation "l" => privateLayout frame origin m C J desc gap

/-- The original supplied inputs, the one reserved gap and exactly the
descriptions assigned to this cell occupy the complete compact receiving slab. -/
theorem cell_bank_size (c : Fin C) :
    let slots := fun v : SuppliedWord N cell => v.1
    let getCell := Sum.elim (Sum.elim slots id) (cell ∘ original)
    let widths := Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin C => gap)) (fun _ : Fin J => desc)
    DataSlabs.size getCell widths c =
      suppliedSize N cell c+gap+DataSlabs.size (cell ∘ original) (fun _ => desc) c := by
  intro slots getCell widths
  change (∑ i, if getCell i=c then widths i else 0)=_
  rw [Fintype.sum_sum_type]
  change DataSlabs.size (Sum.elim slots id) (Sum.elim (supplyWidth N cell) (fun _ : Fin C => gap)) c + _=_
  rw [reservedSize,dataSlabs_size]
  rfl

include net codes fit image

/-- The RAM census of every final cell equals the semantic supplied widths
and the original descriptions whose retained hosts lie in this cell. -/
theorem Image.private_census (c : Fin C) :
    mem ((l).supplied+c.val)+gap+PrivatePlacement.prefixCounts ((l).owner mem) desc J c.val =
      suppliedSize N cell c+gap+DataSlabs.size (cell ∘ original) (fun _ => desc) c := by
  have facts := image.placed N cell aux siteID edgeID portID F net codes fit original live origin mem
  have owners (i : Fin J) : (l).owner mem i.val = (cell (original i)).val := by
    simpa only [privateLayout,PrivatePlacement.Layout.owner,Directory.ISA.placement,Nat.mul_comm 2 i.val]
      using congrArg Prod.fst (facts.1 i)
  have supplied : mem ((l).supplied+c.val)=suppliedSize N cell c := by
    simpa only [privateLayout,PrivatePlacement.Layout.supplied,bases,Nat.mul_comm 2 m] using facts.2.1 c
  rw [supplied]
  apply congrArg (suppliedSize N cell c + gap + ·)
  have loc (i : Fin J) : (cell ∘ original) i=c ↔ (l).owner mem i.val=c.val :=
    Fin.ext_iff.trans (by simp only [owners,Function.comp_apply])
  simp only [DataSlabs.size,loc,PrivatePlacement.prefixCounts]
  exact (Fin.sum_univ_eq_sum_range (fun i => if (l).owner mem i=c.val then desc else 0) J).symm

/-- Actual cell-wise capacity proves all native prefix pointers fit. This only
charges descriptions belonging to the currently addressed cell. -/
theorem Image.privateFit_of_census {stride : ℕ} (fr : frame+92 < 2^w)
    (ctl : mem (frame+92)+8 < 2^w) (arr : (bases origin m C J).livePairs < 2^w)
    (strideFit : stride < 2^w) (room : ∀ c, suppliedSize N cell c+gap+
      DataSlabs.size (cell ∘ original) (fun _ => desc) c ≤ stride) : (l).Fits w mem := by
  have facts := image.placed N cell aux siteID edgeID portID F net codes fit original live origin mem
  have owners (i : Fin J) : (l).owner mem i.val = (cell (original i)).val := by
    simpa only [privateLayout,PrivatePlacement.Layout.owner,Directory.ISA.placement,Nat.mul_comm 2 i.val]
      using congrArg Prod.fst (facts.1 i)
  constructor
  case frame => exact fr
  case control => exact ctl
  case owners => intro i hi; exact (owners ⟨i,hi⟩).trans_lt (cell (original ⟨i,hi⟩)).isLt
  case values =>
    intro i hi
    let c := cell (original ⟨i,hi⟩)
    have key : (l).owner mem i=c.val := owners ⟨i,hi⟩
    have full := (image.private_census N cell aux siteID edgeID portID F net codes fit original live
      frame origin desc gap c).trans_le (room c)
    have mono : PrivatePlacement.prefixCounts ((l).owner mem) desc (i+1) c.val ≤
        PrivatePlacement.prefixCounts ((l).owner mem) desc J c.val :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hi)
    simp only [PrivatePlacement.prefixCounts,Finset.sum_range_succ,key,ite_true] at mono
    change mem ((l).supplied+(l).owner mem i)+gap+PrivatePlacement.prefixCounts ((l).owner mem) desc i ((l).owner mem i) < _ ∧
      PrivatePlacement.prefixCounts ((l).owner mem) desc i ((l).owner mem i)+desc < _
    rw [key]
    unfold PrivatePlacement.prefixCounts at full ⊢
    omega
  all_goals dsimp only [privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied] at arr ⊢
  all_goals omega

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedRoutingLabelBudget.lean
section

/-! # The label-selection budget on the actual compact demand array

At the chosen paper scales both variance estimates hold for the cable and data rows
emitted by geometry. Cell incidences use the local expanded weight. The total data
volume uses the per-team processor tails, independent of the placement of their contents.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing Shortening CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA Finset
open BorderVNP.Cube Cube.Physical Cube.Balancing TeamScales Filter
open scoped Classical
open private list_get_sum from OAI.Computability.BorderVNP.CellPacketGeometrySiteSort

private theorem live_volume {D C : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) :
    Fintype.card (LiveBit N cell) = Diagonal.ExternalSew.intercellWidth N cell := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, Diagonal.ExternalSew.intercellWidth,testedWidth]
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro e unused
    have h : ¬ cell (N.src e) ≠ cell (N.dst e) := fun live => unused ⟨⟨e,live⟩,rfl⟩
    simp [h]
  · intro e
    simp [e.property]

private theorem data_volume (rows : List Directory.Row) :
    Fintype.card (Bits (fun i : Fin rows.length => rows[i.val].width)) = (rows.map Directory.Row.width).sum := by
  rw [Fintype.card_sigma, list_get_sum]
  simp only [Fintype.card_fin]
  rfl

/-- The balancing scan receives a genuine `PackedLabelBudget` for every sufficiently
large processor size and for every realized native layout at that size. The length
threshold precedes the choice of the field-dependent local programs, number of teams,
compact row pointers, network, and receiving-cell map. -/
theorem eventually_native_labelBudget {α ξ : ℝ} (hα : 0 < α) (a : ℕ) (hξ : ξ < α/3)
    (hgap : 24*α*a+1/4 < 1-ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ {D C s m t d k w W : ℕ} {P σ : Type} [Fintype P] [Fintype σ]
      {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ)
      (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin t)
      (F : Fields s m t C d k w σ) (x : σ → Bool)
      (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
      (head origin gap : ℕ) (before after : ℕ → ℕ) (prior payload : N.Site → ℕ),
      Represents N cell aux siteID edgeID portID F x → (∀ c, (F.cells c).val = c.val) →
      (∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w) →
      (∀ p, bits (live p) = dir.block) → dir.DestinationBounds → 0 < dir.teams → 0 < dir.fields →
      dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2) →
      dir.literal = literal α n → (∀ j, dir.description ≤ payload (old j)) →
      Image F (siteID ∘ old) (portID ∘ live ∘ finProdFinEquiv.symm) x origin before →
      (privateLayout head origin m C dir.entries dir.description gap).Image before dir.entries after →
      (privateLayout head origin m C dir.entries dir.description gap).Fits W before →
      let X := exterior ξ dir.processors n
      let rows := dir.directory (Directory.ISA.placement after (bases origin m C dir.entries).privatePairs)
        (Directory.ISA.placement after (bases origin m C dir.entries).livePairs)
      Diagonal.ExternalSew.intercellWidth N cell ≤ 2*dir.teams*X →
      (∀ c, localRecords N true prior payload (fun v => cell v = c) ≤ TeamScales.width n (1/5)) →
      ∀ recv : Fin rows.length → Fin C, (∀ i, (recv i).val = rows[i.val].cell) →
        PackedLabelBudget N cell recv (fun i => rows[i.val].width) (dir.teams*X : ℕ)
          (TeamScales.width n (1/4)) (labelCount α a n) := by
  have he : 0 < 1-ξ := by nlinarith [Nat.cast_nonneg (α := ℝ) a]
  filter_upwards [eventually_balancing_slack hα a hgap, eventually_exterior_volume_lower he,
    eventually_literals_le hξ 3, eventually_ge_atTop 1] with n variance volume outgoing hn
  intro D C s m t d k w W P σ _ _ bits N cell aux siteID edgeID portID F x dir old live head origin gap
    before after prior payload net code fit widthEq bound teams fields tails literalEq desc img run room X rows wires localCap recv atCell
  have hM := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) (1/4 : ℝ))
  change (TeamScales.width n (1/4) : ℝ) ≤ (n:ℝ)^(1/4 : ℝ) at hM
  have hw := volume dir.processors dir.teams bound.processors teams
  rw [Nat.mul_comm] at hw
  have hv := variance (dir.teams*X : ℕ) (TeamScales.width n (1/4)) hw (Nat.cast_nonneg _) hM
  have localRoom : TeamScales.width n (1/5) ≤ TeamScales.width n (1/4) :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num))
  have arrivals := img.private_incoming N cell aux siteID edgeID portID F net code fit dir old live
    widthEq bound head origin gap before after run room prior payload desc recv atCell
  refine ⟨?_,?_,fun c => (cable_incidence_le_records N cell prior payload c).trans ((localCap c).trans localRoom),
    fun c => (arrivals c).trans ((localCap c).trans localRoom),hv⟩
  · rw [live_volume]
    exact_mod_cast (wires.trans_eq (by ring : 2*dir.teams*X = 2*(dir.teams*X)))
  · let pp := Directory.ISA.placement after (bases origin m C dir.entries).privatePairs
    let lp := Directory.ISA.placement after (bases origin m C dir.entries).livePairs
    have h := dir.populated_width pp lp bound.processors fields bound.block tails
    rw [literalEq] at h
    have nf : dir.fields+1 ≤ 3 := by have := bound.fields; omega
    have data : (rows.map Directory.Row.width).sum ≤ dir.teams*X := calc
      _ ≤ dir.teams*((dir.fields+1)*(dir.processors*literal α n)) := h
      _ ≤ dir.teams*(3*(dir.processors*literal α n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ nf)
      _ ≤ dir.teams*X := Nat.mul_le_mul_left _ (by simpa only [←Nat.mul_assoc] using outgoing dir.processors)
    rw [data_volume]
    exact_mod_cast data

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedNativeDemandLabels.lean
section

/-! # The label placement fixed by a history's actual delivery directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing Shortening CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA Finset
open BorderVNP.Cube Cube.Physical Cube.Balancing TeamScales Filter
open scoped Classical

open private sum_lanes from OAI.Computability.BorderVNP.PackedNativeDemandRows

/-- Construct the balancing budget for the semantic seven-word array before
installing any guessed shared or private bits. The cell and width of each
incoming item are read directly from its occupied delivery row. -/
theorem eventually_rows_budget {α ξ : ℝ} (hα : 0 < α) (a : ℕ) (hξ : ξ < α/3)
    (hgap : 24*α*a+1/4 < 1-ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ {D C ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
      (N : Network D P bits) (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np)
      (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
      (gap : ℕ) (bounds : dir.DestinationBounds) (prior payload : N.Site → ℕ),
      let list := rows N cell edge port dir old live gap
      let recv := receiver N cell edge port dir old live gap bounds
      let X := exterior ξ dir.processors n
      0 < dir.teams → 0 < dir.fields → dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2) →
      dir.literal = literal α n → (∀ j, dir.description ≤ payload (old j)) →
      (∀ p, bits (live p) = dir.block) → Diagonal.ExternalSew.intercellWidth N cell ≤ 2*dir.teams*X →
      (∀ c, localRecords N true prior payload (fun v => cell v=c) ≤ TeamScales.width n (1/5)) →
      PackedLabelBudget N cell recv (fun i : Fin list.length => list[i.val].width) (dir.teams*X : ℕ)
        (TeamScales.width n (1/4)) (labelCount α a n) := by
  have he : 0 < 1-ξ := by nlinarith [Nat.cast_nonneg (α := ℝ) a]
  filter_upwards [eventually_balancing_slack hα a hgap,eventually_exterior_volume_lower he,
    eventually_literals_le hξ 3,eventually_ge_atTop 1] with n variance volume outgoing hn
  intro D C ne np P _ bits N cell edge port dir old live gap bounds prior payload list recv X teams fields tails
    literalEq desc block wires cap
  let pp := privatePair N cell edge port dir old live gap
  let lp := livePair N cell edge port dir old live gap
  have priv (j : Fin dir.entries) : (pp j.val).1 = (cell (old j)).val :=
    congrArg Prod.fst (keyPair N cell edge port dir old live gap (.inl j))
  have liveCell (p : Fin dir.teams × Fin dir.sites) :
      (lp (p.1.val*dir.sites+p.2.val)).1 = (cell (N.attach (live p))).val :=
    congrArg Prod.fst (keyPair N cell edge port dir old live gap (.inr p))
  have hw := volume dir.processors dir.teams bounds.processors teams
  rw [Nat.mul_comm] at hw
  have hm := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) (1/4 : ℝ))
  have var := variance (dir.teams*X : ℕ) (TeamScales.width n (1/4)) hw (Nat.cast_nonneg _) hm
  have room : TeamScales.width n (1/5) ≤ TeamScales.width n (1/4) :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num))
  refine ⟨?_,?_,fun c => (cable_incidence_le_records N cell prior payload c).trans ((cap c).trans room),?_,var⟩
  · rw [live_volume]
    exact_mod_cast wires.trans_eq (by ring : 2*dir.teams*X = 2*(dir.teams*X))
  · have h := dir.populated_width pp lp bounds.processors fields bounds.block tails
    rw [literalEq] at h
    have nf : dir.fields+1 ≤ 3 := by have := bounds.fields; omega
    have data : (list.map Directory.Row.width).sum ≤ dir.teams*X :=
      h.trans ((Nat.mul_le_mul_left dir.teams (Nat.mul_le_mul_right _ nf)).trans
        (Nat.mul_le_mul_left _ (by simpa only [←Nat.mul_assoc] using outgoing dir.processors)))
    rw [data_volume]
    exact_mod_cast data
  · intro c
    have h := dir.incoming_le_records N cell pp lp bounds old live prior payload desc block priv liveCell c
    apply le_trans _ (h.trans ((cap c).trans room))
    rw [card_filter,sum_lanes (fun i : Fin list.length => list[i.val].width) (fun i => c = recv i)]
    apply le_of_eq
    congr 1
    funext i
    exact propext (Fin.ext_iff.trans (eq_comm.trans (by rw [receiver_val]; rfl)))

/-- Order occupied directed edges by the actual sparse physical RAM slot. -/
noncomputable def cableOrder {D C ne : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) :
    N.CrossingEdge cell ≃ Fin (Fintype.card (N.CrossingEdge cell)) :=
  (NativeIntervals.exists_ordered_rows ((Function.Embedding.subtype _).trans edge)).choose

/-- The monotone addresses of those ordered cables are exactly their stored row slots. -/
theorem cableOrder_stored {D C ne : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) :
    ∃ row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin ne,
      ∀ e : N.CrossingEdge cell, row (cableOrder N cell edge e) = edge e.val :=
  (NativeIntervals.exists_ordered_rows ((Function.Embedding.subtype _).trans edge)).choose_spec

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedNativeDemandPacket.lean
section

/-! # The signed physical packet for the numbered cell and cable directories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing Diagonal Diagonal.CellEntries BorderVNP.Cube Cube.Physical
open scoped Classical

variable {D C ne np r : ℕ} {P Team K : Type} [Fintype P] [Field K] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (gap : ℕ) (bounds : dir.DestinationBounds)
    (cube : FixedCube K) (teams : Fin (r+1) ≃ Team) {d : ℕ} (hd : 0<d) {volume : ℝ} {cap : ℕ}

local notation "list" => rows N cell edge port dir old live gap
local notation "recv" => receiver N cell edge port dir old live gap bounds
local notation3 (prettyPrint := false) "cost" => fun i : Fin (list).length => (list)[i.val].width

/-- The selected packet uses physical sparse-cable order and the native ascending
cell scan. Its greedy scheduling sees exactly the certified delivery list. -/
noncomputable def packet
    (budget : PackedLabelBudget N cell recv cost volume cap (d^(cube.pred+1))) :
    PacketPlacement Team cube.pred d cube.b cube.h cube.copies N :=
  PacketPlacement.ofNativeMean teams cube.width N cell recv cost (cableOrder N cell edge)
    (List.finRange C) (List.nodup_finRange _) (by ext; simp) hd cube.block_pos budget

/-- Deterministic native team stored for every selector and every group
of the common signed packet, including groups with zero outgoing volume. -/
theorem packet_owner (budget : PackedLabelBudget N cell recv cost volume cap (d^(cube.pred+1)))
    (sel : Packet cube.pred d (blocksFor volume (cube.h*cube.b) (d^(cube.pred+1))) →
      Selector cube.pred cube.copies cube.h) (g : Fin d) :
    teams.symm ((packet N cell edge port dir old live gap bounds cube teams hd budget).team sel g) =
      greedyOwner r cube.b cube.width (meanPackedLabel N cell recv cost (List.finRange C) cube.pred d hd)
        recv cost sel g :=
  teams.symm_apply_apply _

/-- The physical scheduler writes the owner of the packet selected on this
same published geometry, for the actual passing length declaration. -/
theorem packet_owner_stored {l : GroupWeights.Layout} {tl : TeamNative.Layout}
    (teamOrder : Fin (tl.r+1) ≃ Team) (positive : 0<l.groups)
    (budget : PackedLabelBudget N cell recv cost volume cap (l.groups^(cube.pred+1)))
    (ids : Fin C ≃ Fin l.cells) {before after : ℕ → ℕ}
    (scheduled : GroupWeights.ScheduleResult l tl before after)
    (sel : Packet cube.pred l.groups (blocksFor volume (cube.h*cube.b) (l.groups^(cube.pred+1))) →
      Selector cube.pred cube.copies cube.h)
    {decl : LengthDeclaration cube.pred l.groups} (accepted : passesLengths cube.b cube.width sel decl)
    (image : GroupWeights.PhysicalImage l before (blocksFor volume (cube.h*cube.b) (l.groups^(cube.pred+1)))
      cube.b cube.copies cube.h decl (meanPackedLabel N cell recv cost (List.finRange C) cube.pred l.groups positive ∘ ids.symm)
      (ids ∘ recv) cost) (g : Fin l.groups) :
    after (tl.owners+g.val) =
      (teamOrder.symm ((packet N cell edge port dir old live gap bounds cube teamOrder positive budget).team sel g)).val :=
  PacketPlacement.ofNativeMean_owner_stored teamOrder cube.width N cell recv cost ids (cableOrder N cell edge)
    (List.finRange C) (List.nodup_finRange _) (by ext; simp) positive cube.block_pos budget scheduled sel accepted image g

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedDemandPacket.lean
section

/-! # A single signed packet family on the public evaluator histories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing PhysicalEpochs DeckGrid
open Diagonal Diagonal.CellEntries Diagonal.ExternalSew TeamContraction TeamScales Filter EnrichedOuter
open ParseBatch ParseBatchVerifier Prewire VPVNP RoutingOutputs
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {n r d T copies header work R ell : ℕ}
    (plan : SeedPlan S n r d T copies header work)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "block" => GridHosts.inputBlockWidth r n axes d
local notation "mass" => initialMass (D := D) n r d copies header
local notation "admit" => Boundary.Good (S:=S) (start:=d+1)
  (bits:= fun _ : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) => copies*GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d)
  (shape:=boundaryShape S (d+1)) (w:=60*logWidth r n) (boundaryBudget S mass)
local notation "cap" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local notation "desc" => seedDescriptionWidth n r axes d (header*logWidth r n) (BottomGridBank.bodyBudget cap)

/-- For each native profile, the physical row table determines the label
scan input and the width of every individual charged row before any pin bits. -/
def SignedLabelRows (count : (fan S)^T*copies = R+1) (ell a : ℕ) (α ξ : ℝ) : Prop :=
  ∀ {t pins inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r t pins ell inner n Edge),
  G.program.length+t = literal α n →
  ∀ (order : Fin tiles ≃ (Fin axes → Deck (d+2)))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {g : ℕ} {len : Fin n} {st : Fin g} (W : WiredWitness G len D axes d order st)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G axes d order pos copies).Tables K)
    (words : Boundary.Pins S (d+1) (boundaryShape S (d+1)) (60*logWidth r n) 0 → Bool)
    (ready : admit 0 (Boundary.seedState S G d order pos copies table words)),
    let dir := freeDirectory R r (G.program.length+t) ell tiles block ((fan S)^T*tiles) desc
    ∃ bounds : dir.DestinationBounds,
    let bottom : Admissible admit 0 := ⟨_,ready⟩
    let M := plan.compiled.machine
    ∀ (q : (packHistory bottom M.epoch T).Index) {cells : ℕ}
      (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells),
      let state := ((packHistory bottom M.epoch T).term q).val
      let N := enrichedSewnLayout G axes d order pos count M bottom rfl q
      let cell (v : N.Site) := number (reduceMove (depth S (d+1) T) (state.route.origin v))
      let old := originalDescriptionRows M bottom q dir rfl order
      let live := (Equiv.refl (FreeBlock R tiles)).toEmbedding
      ∀ {ce cp : ℕ} (edge : N.Edge ↪ Fin ce) (port : FreeBlock R tiles ↪ Fin cp) (gap : ℕ),
        let list := NativeDemands.rows N cell edge port dir old live gap
        let recv := NativeDemands.receiver N cell edge port dir old live gap bounds
        BorderVNP.Cube.Physical.PackedLabelBudget N cell recv (fun i : Fin list.length => list[i.val].width)
          ((R+1)*exterior ξ r n : ℕ) (TeamScales.width n (1/4)) (BorderVNP.Cube.labelCount α a n)


variable (count : (fan S)^T*copies = R+1)
    {time pins inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r time pins ell inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (pos : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {g : ℕ} {len : Fin n} {st : Fin g} (W : WiredWitness G len D (Fintype.card (Cube D)) d order st)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order pos copies).Tables K)
    (words : Boundary.Pins S (d+1) (boundaryShape S (d+1)) (60*logWidth r n) 0 → Bool)
local notation "initialState" => Boundary.seedState S G d order pos copies table words
variable (ready : Boundary.Good (S:=S) (start:=d+1)
    (bits:=fun _ : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) =>
      copies*GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d)
    (shape:=boundaryShape S (d+1)) (w:=60*logWidth r n)
    (boundaryBudget S (initialMass (D:=D) n r d copies header)) 0
    (Boundary.seedState S G d order pos copies table words))
local notation "bottom" => (Subtype.mk initialState ready : Admissible admit 0)
local notation "M" => plan.compiled.machine
local notation "dir" => freeDirectory R r (G.program.length+time) ell tiles block ((fan S)^T*tiles) desc

variable {F : Type} [Field F] (cube : FixedCube F) (α ξ : ℝ)
    (calibrated : plan.SignedLabelRows count ell (cube.pred+1) α ξ) (lit : G.program.length+time = literal α n)
    (hd : 0 < BorderVNP.Cube.alphabet α n)
    (hp : (fieldSewParams G (Fintype.card (Cube D)) d).Valid)
    {cells : ℕ} (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells) (gap : ℕ)
local notation3 (prettyPrint := false) "validRows" => calibrated G lit order pos W tag sites edges ports table words ready
local notation3 (prettyPrint := false) "net" q => enrichedSewnLayout G axes d order pos count M bottom rfl q

/-- The one packet family indexed only by the native public history. On
each history the real geometry assigns the final cells, sorted sparse cable
addresses, immutable description receivers, and native first-minimum teams. -/
noncomputable def signedPackets (q : (packHistory bottom (M).epoch T).Index) :
    PacketPlacement (Port (fan S) (Fin copies × Unit) T) cube.pred (BorderVNP.Cube.alphabet α n)
      cube.b cube.h cube.copies (net q) := by
  let a := ((packHistory bottom (M).epoch T).term q).val
  let cell := fun v : (net q).Site => number (reduceMove (depth S (d+1) T) (a.route.origin v))
  let edge := FieldExport.mergedEdges (fieldSewParams G axes d) hp a.rows.edge
  let port : FreeBlock R tiles ↪ Fin ((R+1)*tiles) := finProdFinEquiv.toEmbedding
  let old := originalDescriptionRows M bottom q dir rfl order
  let live := (Equiv.refl (FreeBlock R tiles)).toEmbedding
  let bounds := (validRows).choose
  have bud := (validRows).choose_spec q number edge port gap
  exact RoutingOutputs.NativeDemands.packet (net q) cell edge port dir old live gap bounds cube
    (SewnTape.teamNumber (fan S) T copies R count).symm hd bud

/-- The common packet count on every signed history uses exactly the fixed
team exterior volume, including when an individual selector has zero weight. -/
theorem signedPackets_blocks (q : (packHistory bottom (M).epoch T).Index) :
    (plan.signedPackets count G order pos W tag sites edges ports table words ready cube α ξ calibrated lit
      hd hp number gap q).blocks =
      BorderVNP.Cube.Physical.blocksFor ((R+1)*exterior ξ r n : ℕ) (cube.h*cube.b)
        ((BorderVNP.Cube.alphabet α n)^(cube.pred+1)) := rfl

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end
