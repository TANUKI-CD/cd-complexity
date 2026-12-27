-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalExternalTileLookup
import OAI.Computability.BorderVNP.DiagonalExternalSewFieldRows
import OAI.Computability.BorderVNP.PackedHistoryNormalizedRAM
import OAI.Computability.BorderVNP.PackedInheritedProfileRoom
import OAI.Computability.BorderVNP.PackedFieldBoundSites
import OAI.Computability.BorderVNP.CubeScatterPaddingArenaFields
import OAI.Computability.BorderVNP.PackedBottomRetainedBudget
import OAI.Computability.BorderVNP.PackedFinalTieTerminal
import OAI.Computability.BorderVNP.DiagonalSignedDemandPacket
import OAI.Computability.BorderVNP.PackedInheritedWorkBoundary
import OAI.Computability.BorderVNP.PackedInheritedWorkJointImage
import OAI.Computability.BorderVNP.PackedNativeDemandCableCast
import OAI.Computability.BorderVNP.DiagonalPositiveHeaderReturns
import OAI.Computability.BorderVNP.PackedNativeDemandDestination
import OAI.Computability.BorderVNP.DiagonalIssuedOriginImage
import OAI.Computability.BorderVNP.PackedSewnWireRoute
import OAI.Computability.BorderVNP.PackedSelectedRecordRanges
import OAI.Computability.BorderVNP.PackedNativeDemandRows
import OAI.Computability.BorderVNP.PackedBundleGeometryHeaders

-- OAI/Computability/BorderVNP/PackedTerminalGroupedHosts.lean
section

/-! # Recovering a sewn block host from the actual grouped terminal port

In the flattened network the original bundle and tile still label a grouped
external port. Its attachment supplies the vertex for every real processor
lane in that block and for every exterior interval endpoint.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.GridHosts

open Crossing Packing TeamContraction FieldExport
open scoped Classical

variable {R r t pins link inner n D groups tiles copies : ℕ} {Edge : Type}
    (G : Wiring R r t pins link inner n Edge) (pos : 0<tiles) (count : groups*copies = R+1)
    (L : Network D (Fin groups × Fin tiles) (fun _ => copies*blockWidth (r*n) tiles))

/-- Use the actual grouped argument's attachment. An index outside the initial
rectangle reads the first tile, the same convention as the bottom deck grid. -/
def attachedHosts : BlockHosts (FineView.layout L (groupedLane G tiles pos groups copies count))
    (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) tiles) := by
  refine ⟨fun z => L.attach ((teamBlocks groups copies count z.1).1,if hi : z.2 < tiles then ⟨z.2,hi⟩ else ⟨0,pos⟩),?_⟩
  intro p
  let a := groupedLane G tiles pos groups copies count p
  let g := blockWidth (r*n) tiles
  have coords := groupedLane_coordinates G pos groups copies count p
  have index : (teamOrdinal p).val/g < tiles := coords.2.1 ▸ a.1.2.isLt
  change L.attach a.1 = _
  apply congrArg L.attach
  apply Prod.ext
  · rfl
  · apply Fin.ext
    have raw : (rawBlock g p).2 = (teamOrdinal p).val/g := by rw [teamOrdinal_val]; rfl
    rw [raw,dite_eq_left index]
    exact coords.2.1

/-- The static pointer name used for each original team and block. -/
def attachedName (offset : Fin groups → ℕ) (copies team block : ℕ) : ℕ :=
  if h : team/copies < groups then offset ⟨team/copies,h⟩+block else 0

/-- All exported block pointers name exactly the physical attachment, including
tiles with no live processor lane. -/
theorem attached_name {s : ℕ} (site : L.Site ↪ Fin s) (offset : Fin groups → ℕ)
    (origin : ∀ z : Fin groups × Fin tiles, (site (L.attach z)).val = offset z.1+z.2.val)
    (u : Fin (R+1)) (i : ℕ) (hi : i < tiles) :
    attachedName offset copies u.val i = (site ((attachedHosts G pos count L).host (u,i))).val := by
  let group := (teamBlocks groups copies count u).1
  have fit : u.val/copies < groups := group.isLt
  rw [attachedName,dite_eq_left fit]
  change _ = (site (L.attach (group,if h : i<tiles then ⟨i,h⟩ else ⟨0,pos⟩))).val
  rw [dite_eq_left hi]
  exact (origin (group,⟨i,hi⟩)).symm

/-- The attachment-defined table agrees with the physical grid constructor's
retained vertex map at each original block. -/
theorem attached_eq_retained {q d : ℕ}
    (order : Fin (tileCount q d) ≃ (Fin q → Cover.Deck (d+2)))
    (position : (Fin q → Cover.Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (N : Network D (Fin groups × Fin (tileCount q d)) (fun _ => copies*inputBlockWidth r n q d))
    (keep : Retains (groupedBottom G q d order position groups copies) N) (u : Fin (R+1)) (i : ℕ) :
    (attachedHosts G Fintype.card_pos count N).host (u,i) =
      (blockHosts G q d order position groups copies count N keep).host (u,i) := by
  let grp := (teamBlocks groups copies count u).1
  let v : Fin (tileCount q d) := if h : i < tileCount q d then ⟨i,h⟩ else ⟨0,Fintype.card_pos⟩
  have owner : order v = baseHost order i := by
    dsimp only [v,baseHost,tileCount]
    split <;> rfl
  exact (keep.attach (grp,v)).trans (congrArg (fun z => keep.site ⟨grp,z⟩) owner)

end Diagonal.ExternalSew.GridHosts

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalSignedHosts.lean
section

/-! # Signed exterior block hosts on the actual native history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch
open scoped Classical BorderVNP.Epoch.Cube
universe u

variable {D m start T : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r t pins link inner n copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {deep : S.floor+1+S.drop*T ≤ start} (count : (fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (GridHosts.tileCount axes gridDepth))
      (fun _ => copies*GridHosts.inputBlockWidth r n axes gridDepth) shape W j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth) order copies)

/-- The block endpoints in the wire export are exactly the retained original
grid hosts used by the signed terminal contraction. -/
theorem enrichedBlockHosts_attached (q : (packHistory bottom M.epoch T).Index) :
    let L := (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout
    GridHosts.attachedHosts G Fintype.card_pos count L = enrichedBlockHosts G axes gridDepth order position count M bottom installed q := by
  intro L
  let retained := (Retains.parallel fun _ : Fin ((fan S)^T) => Retains.ofEq installed.symm).trans (enrichedOuterHosts M bottom q)
  have hosts := fun z : Fin (R+1) × ℕ => GridHosts.attached_eq_retained G count order position L retained z.1 z.2
  change ∀ z, (GridHosts.attachedHosts G Fintype.card_pos count L).host z =
    (enrichedBlockHosts G axes gridDepth order position count M bottom installed q).host z at hosts
  cases h₁ : GridHosts.attachedHosts G Fintype.card_pos count L with
  | mk first ok =>
    cases h₂ : enrichedBlockHosts G axes gridDepth order position count M bottom installed q with
    | mk second ok₂ =>
      rw [h₁,h₂] at hosts
      cases funext hosts
      rfl

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalCompiledNames.lean
section

/-! # Original site selectors on the actual selected machine above the wired grid

The bottom input is the physical grouped seed. The selected geometry
compiler's own rectangular strides determine all retained port addresses.
The immutable private-site selectors and the numeric names of both ends
of each exterior cable are therefore fixed before the profile is supplied.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicCapacity
open BorderVNP.Epoch BorderVNP.Epoch.Round Packing Packing.DeckGrid TeamContraction
open Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts Diagonal.ExternalSew.RowTrace
open EnrichedOuter EnrichedOuter.Boundary TerminalCells
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r t pins link inner n d copies w T : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (order : Fin (tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ d+1}
    (compiled : Compiled (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) =>
      copies*inputBlockWidth r n (Fintype.card (Cube D)) d) deep budget cap w)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K)
    (words : Pins S (d+1) (boundary S (d+1)) w 0 → Bool)
    (good : Good budget 0 (seedState S G d order position copies table words))

local notation "tiles" => tileCount (Fintype.card (Cube D)) d
local notation "leaf" => (Subtype.mk (seedState S G d order position copies table words) good :
  Admissible (Good (S:=S) (start:=d+1) (shape:=boundaryShape S (d+1)) (w:=w)
    (bits:=fun _ : Fin (tileCount (Fintype.card (Cube D)) d) => copies*inputBlockWidth r n (Fintype.card (Cube D)) d) budget) 0)
local notation "leaves" => repeatLeaf (fan S) leaf T
local notation "off" => flatOffset (compiledOffset S (d+1)) T

/-- On every true complete native histogram, the old-port pointer, original
private selector and sewn endpoint name are simultaneously the same physical
row. The immutable selectors only use public schedule data. -/
theorem compiled_grid_names (count : (fan S)^T*copies = R+1)
    (positive : 0<(boundaryShape S (d+1) T).sites)
    (q : (compiled.machine.system.histories T le_rfl leaves).Index) :
    let s := (state (S:=compiled.machine.system) T le_rfl leaves q).val
    let L := (flattenPack T s.pack).layout
    let h := attachedHosts G Fintype.card_pos count L
    (∀ z : Fin ((fan S)^T) × Fin tiles, off z.1+z.2.val = (s.rows.site (L.attach z)).val) ∧
    (∀ z : Fin ((fan S)^T) × Fin tiles, originalPins positive off (finProdFinEquiv z) = s.rows.site (L.attach z)) ∧
    ∀ (u : Fin (R+1)) i, i<tiles → attachedName off copies u.val i = (s.rows.site (h.host (u,i))).val := by
  intro s L h
  have ids (z : Fin ((fan S)^T) × Fin tiles) :
      (s.rows.site (L.attach z)).val = off z.1+z.2.val :=
    compiledRepeated_gridRow compiled leaf (seedState_rows S G d order position copies table words).1 T le_rfl q z
  exact ⟨fun z => (ids z).symm,fun z => originalPin_value positive off z _ (ids z).symm,
    attached_name G Fintype.card_pos count L s.rows.site off ids⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalCompiledExport.lean
section

/-! # Native geometry export of the selected outer machine above the true wired grid

The original immutable description and exterior pointers are computed by
the public schedule. The accepted histogram supplies the dynamic terminal
routes, and its attached grouped ports identify all final cable endpoints.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicCapacity Shortening.PreparedBins
open BorderVNP.Epoch BorderVNP.Epoch.Round Packing TeamContraction
open Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts Diagonal.ExternalSew.RowTrace
open EnrichedOuter EnrichedOuter.Boundary TerminalCells Inherited.WorkWords
open VPVNP VPVNP.BurstRAM VPVNP.VerifierNetwork RoutingISA GeometryFrameEncoding DiagonalResidueRAM
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r t pins link inner n d copies w T : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ d+1}
    (compiled : Compiled (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) =>
      copies*inputBlockWidth r n (Fintype.card (Cube D)) d) deep budget cap w)
    (leaf : Admissible (Good (S:=S) (start:=d+1) (shape:=boundaryShape S (d+1)) (w:=w)
      (bits:=fun _ : Fin (tileCount (Fintype.card (Cube D)) d) => copies*inputBlockWidth r n (Fintype.card (Cube D)) d)
      budget) 0)
    {X : Type} [Fintype X] (base : VerifierNetwork.Frame X (Boundary.Pins S (d+1) (boundary S (d+1)) w 0)) (x : X → Bool)
    (baseValue : base.eval x = leaf.val.words)
    (grid : ∀ i, (leaf.val.rows.site (leaf.val.pack.layout.attach i)).val = i.val)
    {b C active reserve native o : ℕ}

local notation "tileN" => tileCount (Fintype.card (Cube D)) d
local notation "block" => inputBlockWidth r n (Fintype.card (Cube D)) d
local notation "sh" => boundaryShape S (d+1) T
local notation "leaves" => repeatLeaf (fan S) leaf T
local notation "guess" => Slot (fan S) (Machine.Guess S (d+1) (fun _ _ => w)) T
local notation "off" => flatOffset (compiledOffset S (d+1)) T
local notation "Γ" => (X ⊕ Fin reserve) ⊕ Pins S (d+1) (boundaryShape S (d+1)) w T
local notation "Z" => Wires (allowedMoves (Cube D) S.budget) (Fintype.card (Cube D))
    (EnrichedOuter.depth S (d+1) T) (Shape.sites (boundaryShape S (d+1) T)) (Shape.edges (boundaryShape S (d+1) T)) w b

include baseValue grid in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
/-- All native row outputs for the true selected grid branch, with fixed
source IDs and no separate field-correctness or endpoint oracle. -/
theorem compiled_grid_export (count : (fan S)^T*copies = R+1)
    (number : (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin C)
    (positive : 0<(sh).sites) (vf : (sh).sites ≤ 2^w) (cf : C ≤ 2^b)
    (blockPos : 0<block) (blockSmall : block≤link) (pw : copies*block<2^w) (hb : b≤w) (hw : w≤native)
    (ord : guess ≃ Fin active) (fits : active ≤ reserve) (word : Fin reserve → Bool)
    (aux : VerifierNetwork.Frame Γ (Fin (sh).sites × Fin w)) (rest : VerifierNetwork.Frame (Z ⊕ Bool) (Outputs o w))
    (q : (compiled.machine.system.histories T le_rfl leaves).Index)
    (selected : readProfile ord fits word = encode compiled.machine.codec T le_rfl leaves q)
    {pub : Arg → Word native} {mac : TeamOpcode.Macros native 8} {bank after : Bank native}
    {mem result : Memory native} {fresh dest clock : ℕ} {es : List (TeamRAM.Event native)} :
    let s := (state (S:=compiled.machine.system) T le_rfl leaves q).val
    let N := (flattenPack T s.pack).layout
    let host := attachedHosts G Fintype.card_pos count N
    let p : FieldExport.Params := ⟨R,r,G.program.length+t,link,block,tileN⟩
    let hp : p.Valid := ⟨blockPos,blockSmall,gridRoom G Fintype.card_pos⟩
    let original := originalPins (tiles:=tileN) positive off
    let F := TerminalCells.fields (Move:=allowedMoves (Cube D) S.budget) (q:=Fintype.card (Cube D))
      (d:=EnrichedOuter.depth S (d+1) T) (E:=(sh).edges) vf cf (groupRow (tiles:=tileN) off) (fun _ => copies*block)
    let B := FieldExport.fields F p (attachedName off copies)
    let src := FieldExport.withSewnFields (boundFrame (factorEnum D) number cf (VerifierNetwork.Frame.initial Sum.inr) aux)
    let hist := compile compiled.machine.steps T le_rfl (repeatLeaf (fan S) base T)
    let y := Sum.elim (Sum.elim x word) (fun j => hist.eval (Sum.elim x (readProfile ord fits word)) (.inl j))
    let emit := terminalEmitter B hb original id rest src
    ∀ size : N.Site → ℕ, Covers s.rows.site size aux y →
    GeometryReturn pub mac bank mem fresh dest clock (emittedWords hist ord fits emit x word) es after result →
      (∀ z : Fin ((fan S)^T) × Fin tileN, original (finProdFinEquiv z) = s.rows.site (N.attach z)) ∧
      CellAddressPhysical.Represents (FieldExport.finalLayout p host)
        (fun v => number (reduceMove (EnrichedOuter.depth S (d+1) T) (s.route.origin v))) size s.rows.site
        (FieldExport.mergedEdges p hp s.rows.edge) finProdFinEquiv.toEmbedding B (src.eval y) ∧
      RoutingISA.Runs pub mac GeometryAdvice.reconstruct bank mem es after result ∧ traceCost es ≤ clock ∧
      RoutingOutputs.Image B original id (src.eval y) dest (readings result) ∧
      (∀ i : Fin o, result (dest+((sh).edges+p.slots)*3+
        RoutingOutputs.count ((sh).edges+p.slots) C ((fan S)^T*tileN) ((R+1)*tileN)+i.val) =
        DiagonalResidueRAM.word native (ParseBatchSort.value fun j => rest.eval (src.eval y) (.inl (i,j)))) ∧
      ∀ a < fresh, result a = mem a := by
  intro s N host p hp original F B src hist y emit size covers run
  have named (z : Fin ((fan S)^T) × Fin tileN) : (s.rows.site (N.attach z)).val = off z.1+z.2.val :=
    compiledRepeated_gridRow compiled leaf grid T le_rfl q z
  have orig (z : Fin ((fan S)^T) × Fin tileN) : original (finProdFinEquiv z) = s.rows.site (N.attach z) :=
    originalPin_value positive off z _ (named z).symm
  have labels := attached_name G Fintype.card_pos count N s.rows.site off named
  have copiesPos : 0<copies := Nat.pos_of_ne_zero (fun h => by rw [h,Nat.mul_zero] at count; omega)
  have blockFit : block < 2^w := (Nat.le_mul_of_pos_left _ copiesPos).trans_lt pw
  exact ⟨orig,Machine.checked_sewn_image compiled.machine leaf base x baseValue number vf cf pw hb hw ord fits word
    off aux q selected p hp blockFit (groupedLane G tileN Fintype.card_pos ((fan S)^T) copies count)
    (attachedName off copies) original rest (fun z => (named z).symm) size covers host
    (fun u i hi => (labels u i hi).trans (by rfl)) run⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedTerminalSignedRows.lean
section

/-! # Canonical signed terminal rows on the selected native profile -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicCapacity Shortening.PreparedBins
open BorderVNP.Epoch BorderVNP.Epoch.Round Packing TeamContraction ParseBatch
open Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts Diagonal.ExternalSew.RowTrace
open EnrichedOuter EnrichedOuter.Boundary TerminalCells Inherited.WorkWords
open VPVNP VPVNP.BurstRAM VPVNP.VerifierNetwork RoutingISA GeometryFrameEncoding DiagonalResidueRAM
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r t pins link inner n copies w T start : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes d : ℕ) (order : Fin (tileCount axes d) ≃ (Fin axes → Deck (d+2)))
    (position : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    (C : Compiled (fun _ : Fin (tileCount axes d) => copies*inputBlockWidth r n axes d) deep budget cap w)

local notation "tiles" => tileCount axes d
local notation "block" => inputBlockWidth r n axes d
local notation "sh" => boundaryShape S start T
local notation "offs" => flatOffset (compiledOffset S start) T

variable (leaf : Admissible (Good (S := S) (start := start) (shape := boundaryShape S start) (w := w)
    (bits := fun _ : Fin (tileCount axes d) => copies*inputBlockWidth r n axes d) budget) 0)
    (installed : leaf.val.pack.layout = (DeckGrid.wiredGrid G axes d order position).groupedRepeat
      (fun _ : Fin (tileCount axes d) => inputBlockWidth r n axes d) order copies)
    (leafRows : ∀ a : Fin (tileCount axes d), (leaf.val.rows.site (leaf.val.pack.layout.attach a)).val = a.val)
    {X : Type} [Fintype X] (base : VerifierNetwork.Frame X (Pins S start (boundaryShape S start) w 0)) (x : X → Bool)
    (initial : base.eval x = leaf.val.words) {b cells reserve : ℕ}
    (widths : ℕ → ℕ) (ord : ∀ j, Machine.Guess S start (fun _ _ => w) j ≃ Fin (widths j))
    (fit : broadcastWidth (fan S) widths T ≤ reserve)

local notation "Γ" => (X ⊕ Fin reserve) ⊕ Pins S start (boundaryShape S start) w T

variable {np : ℕ} (header : Inherited.WorkWords.Ports np) (port : Fin (tileCount axes d) ↪ Fin np)
    (ranges : WidthRanges S start T w)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (entry : e.Entry → ℕ) (B₀ : ℕ)
    (widthBase : VerifierNetwork.Frame X (OuterWidthPins S start (boundaryShape S start) w 0))
    (old : Inherited.Site.Programs leaf.val.pack.layout)
    (small : (PortTable.mk np port header).Widths (fun _ : Fin (tileCount axes d) => copies*inputBlockWidth r n axes d) w)
    (room : 2*(S.publicProgramFactor^T*B₀)<2^w) (basePorts : header.Reads leaf.val.pack.layout leaf.val.rows.site port)
    (baseCap : PhysicalEpochs.SiteCap leaf.val.route old.bankFields true B₀)
    (baseRead : WidthReads leaf.val old (widthBase.eval x))

include leafRows small room basePorts baseCap baseRead in
set_option maxHeartbeats 1600000 in
/-- The signed terminal's true sewn endpoints, cell owners, cable widths,
and retained pre-sew program extents are read on the same
native profile word. The surviving site row numbers are those in the
physical original-grid directory. These extents are the work inputs to
the final incidence scan that prepares the sewn site programs. -/
theorem compiledSigned_retained_fields (count : (fan S)^T*copies = R+1)
    (number : (Cube D → Deck (EnrichedOuter.depth S start T+1)) ≃ Fin cells)
    (vf : (sh).sites ≤ 2^w) (cf : cells ≤ 2^b) (blockPos : 0 < block) (blockSmall : block ≤ link)
    (wordFit : copies*block < 2^w)
    (q : (packHistory leaf C.machine.epoch T).Index) :
    let s := ((packHistory leaf C.machine.epoch T).term q).val
    let p : FieldExport.Params := ⟨R,r,G.program.length+t,link,block,tiles⟩
    let hp : p.Valid := ⟨blockPos,blockSmall,gridRoom G Fintype.card_pos⟩
    let word := (C.machine.nativeCode leaf base x initial widths ord fit q).val
    let hist := compile C.machine.steps T le_rfl (repeatLeaf (fan S) base T)
    let y := Sum.elim (Sum.elim x word) (fun j => hist.eval
      (Sum.elim x (readProfile (broadcastOrder (fan S) widths ord T) fit word)) (.inl j))
    let F := TerminalCells.fields (Move := allowedMoves (Cube D) S.budget) (q := Fintype.card (Cube D))
      (d := EnrichedOuter.depth S start T) (E := (sh).edges) vf cf (@groupRow ((fan S)^T) tiles offs) (fun _ => copies*block)
    let aux := C.nativeWidthColumn header ranges widthBase widths ord fit true
    let size := fun v => (C.machine.terminalPrivatePrograms (C.privateSiteRows port seeds) entry leaf old q v).program.size
    let source := boundFrame (factorEnum D) number cf (VerifierNetwork.Frame.initial Sum.inr) aux
    CellAddressPhysical.Represents (enrichedSewnLayout G axes d order position count C.machine leaf installed q)
        (fun v => number (reduceMove (EnrichedOuter.depth S start T) (s.route.origin v))) size s.rows.site
        (FieldExport.mergedEdges p hp s.rows.edge) finProdFinEquiv.toEmbedding (FieldExport.fields F p (attachedName offs copies))
        ((FieldExport.withSewnFields source).eval y) := by
  intro s p hp word hist y F aux size source
  let N := flattenPack T s.pack
  have cover : Covers s.rows.site size aux y := C.terminal_native_widths header ranges widthBase widths ord fit port seeds
    entry B₀ x leaf old base initial small room basePorts baseCap baseRead q true _
  let routePins := VerifierNetwork.Frame.initial (Sum.inr : Pins S start (boundaryShape S start) w T → Γ)
  have read : routePins.eval y = s.words := by
    have projected : routePins.eval y = output C.machine.steps T le_rfl (repeatLeaf (fan S) base T) x
        (readProfile (broadcastOrder (fan S) widths ord T) fit word) := by funext j; simp [routePins,y,hist,output]
    exact projected.trans (C.machine.nativeCode_state leaf base x initial widths ord fit q)
  have names (z : Fin ((fan S)^T) × Fin tiles) : (s.rows.site (N.layout.attach z)).val = offs z.1+z.2.val :=
    compiledPack_gridRow C leaf leafRows T le_rfl q z
  have old := route_represents (factorEnum D) number N s.route.flatten s.rows.flatten s.dummy
    finProdFinEquiv.toEmbedding vf cf (groupRow offs) (fun _ => copies*block)
    (fun z => (groupRow_pair offs z).trans (names z).symm) (fun _ => rfl) (fun _ => wordFit)
    (fun i hi => (hi ⟨finProdFinEquiv.symm i,finProdFinEquiv.apply_symm_apply i⟩).elim)
    routePins aux y (read.symm ▸ ((packHistory leaf C.machine.epoch T).term q).property.ready.flatten)
    size cover.live cover.hole
  let hosts := enrichedBlockHosts G axes d order position count C.machine leaf installed q
  have named (u : Fin (R+1)) (i : ℕ) (hi : i < tiles) :
      attachedName offs copies u.val i = (F.sites (s.rows.site (hosts.host (u,i)))).val := by
    have h := attached_name G Fintype.card_pos count N.layout s.rows.site offs names u i hi
    rw [enrichedBlockHosts_attached G axes d order position count C.machine leaf installed q] at h
    exact h
  have copiesPos : 0 < copies := Nat.pos_of_ne_zero (fun h => by rw [h,Nat.mul_zero] at count; omega)
  exact FieldExport.frame_represents p hp N.layout (groupedLane G tiles Fintype.card_pos ((fan S)^T) copies count)
    hosts _ size s.rows.site s.rows.edge finProdFinEquiv.toEmbedding F source y old (attachedName offs copies) named
    ((Nat.le_mul_of_pos_left _ copiesPos).trans_lt wordFit)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedSewnFragmentSelectedFields.lean
section

/-! # Native fields of both terminal fragment directories

The grouped port directory determines the original block host on either initial grid.
Each canonical profile broadcast drives both endpoint scans and the public sparse
cable rows, with all numerical fit conditions derived from the original bank cap.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicCapacity Shortening.PreparedBins
open BorderVNP.Epoch BorderVNP.Epoch.Round Packing TeamContraction ParseBatch
open Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts Diagonal.ExternalSew.RowTrace
open EnrichedOuter EnrichedOuter.Boundary TerminalCells Inherited.WorkWords Packing.Inherited Packing.SewnField FieldExport
open VPVNP VPVNP.BurstRAM VPVNP.VerifierNetwork RoutingISA GeometryFrameEncoding DiagonalResidueRAM
open private localRecords_mono from OAI.Computability.BorderVNP.ShortenEpochSampleMean
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r t pins link inner n copies w T start : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes d : ℕ) (order : Fin (tileCount axes d) ≃ (Fin axes → Deck (d+2)))
    (position : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ start}
    (C : Compiled (fun _ : Fin (tileCount axes d) => copies*inputBlockWidth r n axes d) deep budget cap w)

local notation "tiles" => tileCount axes d
local notation "block" => inputBlockWidth r n axes d
local notation "sh" => boundaryShape S start T
local notation "offs" => flatOffset (compiledOffset S start) T

variable (leaf : Admissible (Good (S := S) (start := start) (shape := boundaryShape S start) (w := w)
    (bits := fun _ : Fin (tileCount axes d) => copies*inputBlockWidth r n axes d) budget) 0)
    (leafRows : ∀ a : Fin (tileCount axes d), (leaf.val.rows.site (leaf.val.pack.layout.attach a)).val = a.val)
    {X : Type} [Fintype X] (base : VerifierNetwork.Frame X (Pins S start (boundaryShape S start) w 0)) (x : X → Bool)
    (initial : base.eval x = leaf.val.words) {b cells reserve : ℕ}
    (widths : ℕ → ℕ) (ord : ∀ j, Machine.Guess S start (fun _ _ => w) j ≃ Fin (widths j))
    (fit : broadcastWidth (fan S) widths T ≤ reserve)

local notation "Γ" => (X ⊕ Fin reserve) ⊕ Pins S start (boundaryShape S start) w T

variable {np : ℕ} (header : Inherited.WorkWords.Ports np) (port : Fin (tileCount axes d) ↪ Fin np)
    (ranges : WidthRanges S start T w)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (entry : e.Entry → ℕ) (B₀ : ℕ)
    (widthBase : VerifierNetwork.Frame X (OuterWidthPins S start (boundaryShape S start) w 0))
    (old : Inherited.Site.Programs leaf.val.pack.layout)
    (small : (PortTable.mk np port header).Widths (fun _ : Fin (tileCount axes d) => copies*inputBlockWidth r n axes d) w)
    (room : 15*(S.publicProgramFactor^T*B₀)<2^w) (basePorts : header.Reads leaf.val.pack.layout leaf.val.rows.site port)
    (baseCap : PhysicalEpochs.SiteCap leaf.val.route old.bankFields true B₀)
    (baseRead : WidthReads leaf.val old (widthBase.eval x))


include leafRows room baseCap seeds entry in
set_option maxHeartbeats 2200000 in
/-- Any saved terminal returning the actual route and old program extent computes
the complete signed sewing fields, including vacant rows and endpoint validity. -/
theorem compiled_terminalFieldReads (count : (fan S)^T*copies=R+1)
    (number : (Cube D → Deck (EnrichedOuter.depth S start T+1)) ≃ Fin cells)
    (vf : (sh).sites ≤ 2^w) (cf : cells ≤ 2^b) (blockPos : 0<block) (blockSmall : block≤link)
    (wordFit : copies*block < 2^w) (q : (packHistory leaf C.machine.epoch T).Index)
    {Words : Type} [Fintype Words]
    (route : VerifierNetwork.Frame Words (Pins S start (boundaryShape S start) w T))
    (aux : VerifierNetwork.Frame Words (Fin (boundaryShape S start T).sites × Fin w))
    (y : Words → Bool) :
    let s := ((packHistory leaf C.machine.epoch T).term q).val
    let L := flattenPack T s.pack
    let p : FieldExport.Params := ⟨R,r,G.program.length+t,link,block,tiles⟩
    let hp : p.Valid := ⟨blockPos,blockSmall,gridRoom G Fintype.card_pos⟩
    let F := TerminalCells.fields (Move := allowedMoves (Cube D) S.budget) (q := Fintype.card (Cube D))
      (d := EnrichedOuter.depth S start T) (E := (sh).edges) vf cf (@groupRow ((fan S)^T) tiles offs) (fun _ => copies*block)
    let src := boundFrame (factorEnum D) number cf route aux
    let lane := groupedLane G tiles Fintype.card_pos ((fan S)^T) copies count
    let hosts := attachedHosts G Fintype.card_pos count L.layout
    let amount := fun u => ((C.machine.terminalPrivatePrograms (C.privateSiteRows port seeds) entry leaf old q) u).program.size
    route.eval y = s.words → WorkWords.Covers s.rows.site amount aux y →
    CellAddressPhysical.Represents (finalLayout p hosts)
      (fun v => number (reduceMove (EnrichedOuter.depth S start T) (s.route.origin v))) amount
      s.rows.site (mergedEdges p hp s.rows.edge) finProdFinEquiv.toEmbedding (FieldExport.fields F p (attachedName offs copies))
      ((withSewnFields src).eval y) ∧
    Fragment.FieldReads L.layout p hp lane hosts s.rows.site s.rows.edge finProdFinEquiv.toEmbedding
      F (attachedName offs copies) FinalTies.routePresent ((withSewnFields src).eval y)
      (fun u => ((C.machine.terminalPrivatePrograms (C.privateSiteRows port seeds) entry leaf old q) u).program.size) := by
  intro s L p hp F src lane hosts amount geo cover
  let rows := C.privateSiteRows port seeds
  let prior := C.machine.terminalPrivatePrograms rows entry leaf old q
  have names (z : Fin ((fan S)^T) × Fin tiles) : (s.rows.site (L.layout.attach z)).val = offs z.1+z.2.val :=
    compiledPack_gridRow C leaf leafRows T le_rfl q z
  have copiesPos : 0 < copies := Nat.pos_of_ne_zero (fun h => by rw [h,Nat.mul_zero] at count; omega)
  have oldFit (u : L.layout.Site) : incoming L.layout u < 2^w := by
    have covered := (cover.live u).symm.trans_lt (ParseBatchSort.value_lt _)
    exact (prior u).size.symm.le.trans_lt ((Nat.le_add_left _ _ : (prior u).program.incoming ≤ amount u).trans_lt covered)
  have owner (a : FreeBlock R tiles) : hosts.groupOwner a = L.layout.attach ((teamBlocks _ _ count a.1).1,a.2) := by
    simp only [hosts,attachedHosts,BlockHosts.groupOwner,dite_eq_left a.2.isLt]
    exact congrArg L.layout.attach (Prod.ext rfl (Fin.ext rfl))
  have stagedFit (u : L.layout.Site) : amount u + incoming (finalLayout p hosts) u < 2^w := by
    let data := prior.bankFields
    let tile := reduceMove (EnrichedOuter.depth S start T) (s.route.origin u)
    let test := fun z : L.layout.Site => reduceMove (EnrichedOuter.depth S start T) (s.route.origin z) = tile
    have grouped := grouped_records_of_owner G axes d ((fan S)^T) copies count L.layout hosts owner blockPos blockSmall true
      data.prior data.payload test
    have oldCap := C.machine.terminalPrivatePrograms_bankCap rows entry leaf old true B₀ baseCap q tile
    have single := CellAddresses.wireCapacity_le (finalLayout p hosts) id u data.prior data.payload
    have mono := localRecords_mono (finalLayout p hosts) true data.prior data.payload
      (fun a (ha : id a=u) => congrArg (fun z => reduceMove (EnrichedOuter.depth S start T) (s.route.origin z)) ha)
    have amountCap : amount u ≤ localRecords L.layout true data.prior data.payload test := by
      have h := InheritedBank.payload_incoming_le L.layout data.prior data.payload u test rfl
      exact (Nat.add_le_add (Nat.le_add_right _ _) (prior u).size.le).trans h
    have newBound := single.trans (mono.trans grouped)
    have budgetBound := (Nat.le_add_left _ 1).trans oldCap
    exact (Nat.add_le_add (amountCap.trans budgetBound) (newBound.trans (Nat.mul_le_mul_left 7 budgetBound))).trans_lt (by omega)
  have newFit (u : L.layout.Site) : incoming (finalLayout p hosts) u < 2^w :=
    (Nat.le_add_left _ _).trans_lt (stagedFit u)
  have ready : RouteRows.Ready (factorEnum D) L s.route.flatten s.rows.flatten s.dummy (route.eval y) :=
    geo.symm ▸ ((packHistory leaf C.machine.epoch T).term q).property.ready.flatten
  have checked := TerminalCells.route_represents (factorEnum D) number L s.route.flatten s.rows.flatten s.dummy
    finProdFinEquiv.toEmbedding vf cf (@groupRow ((fan S)^T) tiles offs) (fun _ => copies*block)
    (fun z => (groupRow_pair offs z).trans (names z).symm) (fun _ => rfl) (fun _ => wordFit)
    (fun i hi => (hi ⟨finProdFinEquiv.symm i,finProdFinEquiv.apply_symm_apply i⟩).elim)
    route aux y ready amount cover.live cover.hole
  have post := frame_represents p hp L.layout lane hosts _ amount s.rows.site s.rows.edge finProdFinEquiv.toEmbedding F src y
    checked (attachedName offs copies) (attached_name G Fintype.card_pos count L.layout s.rows.site offs names)
    ((Nat.le_mul_of_pos_left _ copiesPos).trans_lt wordFit)
  have previous : (withSewnFields src).eval y ∘ Sum.inl = src.eval y := by
    funext z
    simp only [withSewnFields,VerifierNetwork.Frame.subst_eval,constants_eval,Function.comp_apply,Sum.elim_inl]
  refine ⟨post,?_,?_,Views.EndpointData.of_rep _ _ _ _ _ post,oldFit,newFit,?_,stagedFit,?_⟩
  · simp only [withSewnFields,VerifierNetwork.Frame.subst_eval,constants_eval,Sum.elim_inr]
    rfl
  · rw [previous]
    exact Views.EndpointData.of_rep _ _ _ _ _ checked
  · intro u
    rw [previous]
    exact checked.stage u
  · intro i
    have eq := congrFun previous (FinalTies.routePresent i)
    change (withSewnFields src).eval y (.inl (FinalTies.routePresent i)) = src.eval y (FinalTies.routePresent i) at eq
    rw [eq]
    exact FinalTies.route_present (factorEnum D) number cf L s.route.flatten s.rows.flatten s.dummy route aux y ready i

include leafRows small room basePorts baseCap baseRead seeds entry in
set_option maxHeartbeats 2200000 in
/-- Both raw fragment circuits read the true old and sewn pointers on the selected
history broadcast. Their word bounds follow from the cumulative private program cap. -/
theorem compiled_fragmentFields (count : (fan S)^T*copies=R+1)
    (number : (Cube D → Deck (EnrichedOuter.depth S start T+1)) ≃ Fin cells)
    (vf : (sh).sites ≤ 2^w) (cf : cells ≤ 2^b) (blockPos : 0<block) (blockSmall : block≤link)
    (wordFit : copies*block < 2^w) (q : (packHistory leaf C.machine.epoch T).Index) :
    let s := ((packHistory leaf C.machine.epoch T).term q).val
    let L := flattenPack T s.pack
    let p : FieldExport.Params := ⟨R,r,G.program.length+t,link,block,tiles⟩
    let hp : p.Valid := ⟨blockPos,blockSmall,gridRoom G Fintype.card_pos⟩
    let word := (C.machine.nativeCode leaf base x initial widths ord fit q).val
    let hist := compile C.machine.steps T le_rfl (repeatLeaf (fan S) base T)
    let y := Sum.elim (Sum.elim x word) (fun j => hist.eval
      (Sum.elim x (readProfile (broadcastOrder (fan S) widths ord T) fit word)) (.inl j))
    let F := TerminalCells.fields (Move := allowedMoves (Cube D) S.budget) (q := Fintype.card (Cube D))
      (d := EnrichedOuter.depth S start T) (E := (sh).edges) vf cf (@groupRow ((fan S)^T) tiles offs) (fun _ => copies*block)
    let aux := C.nativeWidthColumn header ranges widthBase widths ord fit true
    let src := boundFrame (factorEnum D) number cf (VerifierNetwork.Frame.initial Sum.inr) aux
    let lane := groupedLane G tiles Fintype.card_pos ((fan S)^T) copies count
    let hosts := attachedHosts G Fintype.card_pos count L.layout
    Fragment.FieldReads L.layout p hp lane hosts s.rows.site s.rows.edge finProdFinEquiv.toEmbedding
      F (attachedName offs copies) FinalTies.routePresent ((withSewnFields src).eval y)
      (fun u => ((C.machine.terminalPrivatePrograms (C.privateSiteRows port seeds) entry leaf old q) u).program.size) := by
  intro s L p hp word hist y F aux src lane hosts
  let rows := C.privateSiteRows port seeds
  let prior := C.machine.terminalPrivatePrograms rows entry leaf old q
  let amount := fun u => (prior u).program.size
  have bound : 2*(S.publicProgramFactor^T*B₀)<2^w := by omega
  have cover : WorkWords.Covers s.rows.site amount aux y := C.terminal_native_widths header ranges widthBase widths ord fit port seeds
    entry B₀ x leaf old base initial small bound basePorts baseCap baseRead q true _
  let route := VerifierNetwork.Frame.initial (Sum.inr : Pins S start (boundaryShape S start) w T → Γ)
  have geo : route.eval y = s.words := by
    have projected : route.eval y = output C.machine.steps T le_rfl (repeatLeaf (fan S) base T) x
        (readProfile (broadcastOrder (fan S) widths ord T) fit word) := by funext j; simp [route,y,hist,output]
    exact projected.trans (C.machine.nativeCode_state leaf base x initial widths ord fit q)
  exact (compiled_terminalFieldReads G axes d C leaf leafRows port seeds entry B₀ old room baseCap
    count number vf cf blockPos blockSmall wordFit q route aux y geo cover).2

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenSignedPacketGeometry.lean
section

/-! # The actual signed, sewn terminal packet source on the selected frozen profile -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained.Terminal
open Packing.Inherited FrozenTape VPVNP.VerifierNetwork
variable {X Geo : Type} [Fintype X] [Fintype Geo] {sites w d res : ℕ}
    (S : Format) (x : ((X ⊕ Fin res) ⊕ S.Output Geo sites w d) → Bool)
private theorem saved_history_read (z : Pins S.Rows S.Payload d) : (saved S).eval x (.inr z) = (history S).eval x z := by
  simp [saved,history]
private theorem saved_width_read (v : Fin sites) (b : Bool) (j : Fin w) :
    (saved S).eval x (.inl (.inr (v,b,j))) = (width S b).eval x (v,j) := by
  simp [saved,width]
end PackedHistoryCircuit.Retained.Terminal

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open TerminalCells FieldExport GridHosts Diagonal.ExternalSew.RowTrace Packing.CellAddressCircuit Packing.SewnField
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {state : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "w" => 60*logWidth r n
local notation "mass" => initialMass (D:=D) n r d copies headerFactor
local notation "V" => CoverScale.sites (Cube D) (d+1)
local notation "extent" => copies*GridHosts.inputBlockWidth r n axes d
local notation "header" => WorkWords.grouped V extent
local notation "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "geom" => (plan.execute G order position σ).choose.eval x
local notation3 (prettyPrint := false) "old₀" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geom
local notation3 "fmt" => Boundary.seedFormat G order position copies
local notation3 "source" => plan.frozenStart G order position σ

local notation3 (prettyPrint := false) "seed₀" => plan.frozenLeaf G order position W tag sites edges ports table x

variable (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < m)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ)

local notation3 "compiled" => plan.compiled
local notation3 (prettyPrint := false) "steps" => (compiled).tapeSteps fmt header key wr hm
local notation3 (prettyPrint := false) "names" => (compiled).privateSiteRows key seeds


variable {reserve : ℕ} (widths : ℕ → ℕ)
    (ord : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) j ≃ Fin (widths j))
    (fit : broadcastWidth (fan S) widths T ≤ reserve)

local notation3 (prettyPrint := false) "epochFormat" => ProgramSchemas.epoch S (d+1) w fmt T
local notation3 (prettyPrint := false) "aug" => compile steps T le_rfl (repeatLeaf (fan S) source T)
local notation3 (prettyPrint := false) "base" => (plan.execute G order position σ).choose


private theorem merged_mask {az ay : Type} [Fintype az] [Fintype ay] {old : ℕ} {Edge : Type}
    (p : FieldExport.Params) (hp : p.Valid) (edge : Edge ↪ Fin old) (occupied : Fin old → az)
    (f : Frame ay az) (y : ay → Bool)
    (live : ∀ i, (withSewnFields f).eval y (.inl (occupied i))=true ↔ i ∈ Set.range edge)
    (i : Fin (old+p.slots)) :
    (withSewnFields f).eval y (FinalTies.sewnPresent p occupied i) = true ↔ i ∈ Set.range (mergedEdges p hp edge) := by
  apply FinalTies.sewn_present p hp edge occupied f y
  intro j
  simpa only [withSewnFields,Frame.subst_eval,constants_eval,Sum.elim_inl] using live j

private theorem castGroupPort_val {a a' : ℕ} (h : a=a') (j : ℕ)
    (v : Fin ((fan S)^j) × Fin a) :
    (finProdFinEquiv v).val = (Flat.portRows j (privatePorts S (finCongr h).toEmbedding j) v).val := by
  subst a'
  exact (fieldIncomingPorts_val S a j v).symm

variable {R rTime rPins ell rInner : ℕ} {Wire : Type}
    (actual : Wiring R r rTime rPins ell rInner n Wire) (count : (fan S)^T*copies=R+1)
    {cells k packetWidth : ℕ} (cellNumber : (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin cells)
    (vf : (boundaryShape S (d+1) T).sites ≤ 2^(60*logWidth r n)) (cf : cells ≤ 2^k)
    (hg : 0 < inputBlockWidth r n (Fintype.card (Cube D)) d) (short : inputBlockWidth r n (Fintype.card (Cube D)) d ≤ ell)
    (pw : copies*inputBlockWidth r n (Fintype.card (Cube D)) d < 2^(60*logWidth r n))
    (extend : 60*logWidth r n ≤ packetWidth) (room : 15*(S.publicProgramFactor^T*initialMass (D:=D) n r d copies headerFactor) < 2^(60*logWidth r n))
    (hook : Compiled.HookRoom S T (60*logWidth r n) (initialMass (D:=D) n r d copies headerFactor))
    (q : (packHistory (plan.frozenLeaf G order position W tag sites edges ports table x) plan.compiled.machine.epoch T).Index)

local notation3 (prettyPrint := false) "s₁" => ((packHistory seed₀ (compiled).machine.epoch T).term q).val
local notation3 (prettyPrint := false) "N₀" => (flattenPack T (s₁).pack).layout
local notation3 (prettyPrint := false) "code₁" => ((compiled).machine.nativeCode seed₀ base x rfl widths ord fit q).val
local notation3 (prettyPrint := false) "input₁" => Retained.branch aug (broadcastOrder (fan S) widths ord T) fit x code₁
local notation3 (prettyPrint := false) "prior₁" => (compiled).machine.terminalPrivatePrograms names number seed₀ old₀ q
local notation "offs" => flatOffset (compiledOffset S (d+1)) T
local notation "g₁" => inputBlockWidth r n axes d
local notation3 (prettyPrint := false) "p₁" => (⟨R,r,actual.program.length+rTime,ell,g₁,tiles⟩ : FieldExport.Params)
local notation3 (prettyPrint := false) "hp₁" => (⟨hg,short,gridRoom actual Fintype.card_pos⟩ : (p₁).Valid)
local notation3 (prettyPrint := false) "h₁" => attachedHosts actual Fintype.card_pos count N₀
local notation3 (prettyPrint := false) "lane₁" => groupedLane actual tiles Fintype.card_pos ((fan S)^T) copies count
local notation3 (prettyPrint := false) "edge₁" => mergedEdges p₁ hp₁ (s₁).rows.edge
local notation3 (prettyPrint := false) "port₁" => (finProdFinEquiv : FreeBlock R tiles ≃ Fin ((R+1)*tiles)).toEmbedding
local notation3 (prettyPrint := false) "oldPort" => Flat.portRows T (privatePorts S key T)
local notation3 (prettyPrint := false) "finalN" => finalLayout p₁ h₁
local notation3 (prettyPrint := false) "cells₁" => fun v => cellNumber (reduceMove (EnrichedOuter.depth S (d+1) T) ((s₁).route.origin v))
local notation3 (prettyPrint := false) "F₀" => TerminalCells.fields (Move := allowedMoves (Cube D) S.budget) (q := axes)
  (d := EnrichedOuter.depth S (d+1) T) (E := (boundaryShape S (d+1) T).edges) vf cf (@groupRow ((fan S)^T) tiles offs)
  (fun _ => copies*g₁)
local notation3 (prettyPrint := false) "route₁" => Retained.Terminal.route (X := σ) (reserve := reserve) epochFormat
local notation3 (prettyPrint := false) "ext₁" => Retained.Terminal.width (X := σ) (reserve := reserve) epochFormat true
local notation3 (prettyPrint := false) "source₁" => withSewnFields (boundFrame (factorEnum D) cellNumber cf route₁ ext₁)
local notation3 (prettyPrint := false) "F₁" => FieldExport.fields F₀ p₁ (attachedName offs copies)
local notation3 (prettyPrint := false) "source₂" => stagedSource F₁ source₁
local notation3 (prettyPrint := false) "F₂" => Fields.widenWidths (stagedFields F₁) extend (Sum.inr false)
local notation3 (prettyPrint := false) "hist₁" => stagedHistory (Sewn.terminalHistory epochFormat (F₀).sites
  (Grid.physicalOperands actual Fintype.card_pos count hg short F₀ (attachedName offs copies) FinalTies.routePresent))
local notation3 (prettyPrint := false) "saved₁" => (Retained.Terminal.saved epochFormat).eval input₁
local notation3 (prettyPrint := false) "rawState" => sewnPrograms N₀ lane₁ (h₁).bundle (fun _ : FreeBlock R tiles => g₁)
    (freeLane hg (gridRoom actual Fintype.card_pos)) (h₁).groupOwner ((h₁).groupAligned hg (gridRoom actual Fintype.card_pos))
    (s₁).rows.edge oldPort edge₁ port₁ prior₁
local notation3 (prettyPrint := false) "scp" => (epochFormat).schema.append
  (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*tiles) w)

open private oldWire staged_old from OAI.Computability.BorderVNP.PackedNativeDemandDestination

include pw room hook in
/-- With the frozen native code for this history, the actual signed terminal
provides the post-sewing program tape, all its field addresses, and the
true occupied cable and port masks on the same staged output. -/
theorem frozen_signed_packet_geometry :
    (scp).Image ((hist₁).eval (Sum.elim ((source₂).eval input₁) saved₁))
        ((s₁).rows.site.trans Fin.valEmbedding) (fun v => (rawState v).program) ∧
    CellAddressPhysical.Represents finalN cells₁ (fun v => (rawState v).program.size)
      (s₁).rows.site edge₁ port₁ F₂ ((source₂).eval input₁) ∧
    (∀ i, (source₂).eval input₁ (oldWire (FinalTies.sewnPresent p₁ FinalTies.routePresent i)) = true ↔
      i ∈ Set.range edge₁) ∧ ∀ i, true = true ↔ i ∈ Set.range port₁ := by
  have room₂ : 2*(S.publicProgramFactor^T*mass)<2^w := by omega
  have pins := plan.frozen_profile_pins G order position W tag sites edges ports table x wr hm seeds number
    widths ord fit room₂ hook q
  have pin := (pins.2.1 true)
  have row := (Boundary.seedState_rows S G d order position copies table geom).1
  have bounds := plan.frozenLeaf_bankCap G order position W tag sites edges ports table x
  have geo := compiled_terminalFieldReads actual axes d (compiled) seed₀ row key seeds number mass old₀ room
    bounds count cellNumber vf cf hg short pw q route₁ ext₁ input₁ pins.1 pin
  have capPort : ((fan S)^T)*tiles = portCapacity S V T := by
    rw [seedPortCount (D:=D) d]
    simpa only [Parallel.nestedCapacity,pow_zero,one_mul] using (path_count (np:=V) S T 0).symm
  have one : 1 < 2^w := by
    have copiesPos : 0 < copies := Nat.pos_of_ne_zero (fun h => by rw [h,Nat.mul_zero] at count; omega)
    exact (show 1 ≤ copies*g₁ from Nat.mul_pos copiesPos hg).trans_lt pw
  have earlier : (fun z => saved₁ (.inr z)) = (Retained.Terminal.history epochFormat).eval input₁ := by
    exact funext (Retained.Terminal.saved_history_read epochFormat input₁)
  have savedWidth (i : Fin (boundaryShape S (d+1) T).sites) (b : Bool) (j : Fin w) :
      saved₁ (.inl (.inr (i,b,j))) = (Retained.Terminal.width epochFormat b).eval input₁ (i,j) :=
    Retained.Terminal.saved_width_read epochFormat input₁ i b j
  have idEq : (((s₁).rows.site.trans (F₀).sites).trans Fin.valEmbedding) = (s₁).rows.site.trans Fin.valEmbedding :=
    DFunLike.ext _ _ fun _ => rfl
  have image := Grid.staged_terminal_joint_image actual Fintype.card_pos count N₀ h₁ hg short F₀ (attachedName offs copies)
    FinalTies.routePresent epochFormat (s₁).rows.site (s₁).rows.edge oldPort prior₁ source₁ input₁ saved₁ geo.2.zero capPort
    (castGroupPort_val (S:=S) (seedPortCount (D:=D) d) T) geo.2.before geo.2.after geo.2.occupied (by rw [earlier,idEq]; exact pins.2.2)
    (fun v b => (congrArg ParseBatchSort.value (funext (savedWidth ((s₁).rows.site v) b))).trans ((pins.2.1 b).live v)) geo.2.stagedRoom one
  rw [idEq] at image
  refine ⟨image,?_,?_,FinalTies.grouped_port_present p₁⟩
  · let runs := fun v => intervals ((sewnRead N₀ lane₁ (h₁).bundle (fun _ : FreeBlock R tiles => g₁)
      (freeLane hg (gridRoom actual Fintype.card_pos)) (h₁).groupOwner ((h₁).groupAligned hg (gridRoom actual Fintype.card_pos))
      (s₁).rows.edge oldPort edge₁ port₁ v) ∘ Fin.cast (prior₁ v).size)
    have after := staged_represents F₁ source₁ finalN (s₁).rows.site edge₁ port₁ cells₁ (fun v => (prior₁ v).program)
      runs input₁ geo.1 geo.2.stagedRoom
    have zero := staged_constant F₁ source₁ input₁ false
    exact widened_represents (stagedFields F₁) finalN cells₁ _ (s₁).rows.site edge₁ port₁ extend (.inr false)
      ((source₂).eval input₁) (zero.trans geo.2.zero) after
  · intro i
    rw [staged_old]
    exact merged_mask p₁ hp₁ (s₁).rows.edge FinalTies.routePresent
      (boundFrame (factorEnum D) cellNumber cf route₁ ext₁) input₁ geo.2.occupied i

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenSignedEmitter.lean
section

/-! # The fixed public signed terminal packet for the selected cover and copy counts -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open TerminalCells FieldExport GridHosts Diagonal.ExternalSew.RowTrace Packing.CellAddressCircuit Packing.SewnField
open scoped Classical BorderVNP.Epoch.Cube
open CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.History.Native CellPacketGeometry.LiveWords
open Packing.CellAddresses Packing.CellAddressPhysical Packing.RoutingOutputs CellSparse.Packet
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator ParseBatchSort
attribute [local instance] portFintype
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {n r d T copies : ℕ}
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (σ : Type) [Fintype σ] {reserve : ℕ}
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d

local notation "w" => 60*logWidth r n
local notation "sh" => boundaryShape S (d+1) T
local notation "fmt" => Boundary.seedFormat G order position copies
local notation3 (prettyPrint := false) "epochFmt" => ProgramSchemas.epoch S (d+1) w fmt T
local notation "offs" => flatOffset (compiledOffset S (d+1)) T
local notation "J" => (fan S)^T * tiles
local notation "g₁" => inputBlockWidth r n axes d
variable {R rTime rPins ell rInner : ℕ} {Wire : Type}
    (actual : Wiring R r rTime rPins ell rInner n Wire) (count : (fan S)^T*copies=R+1)
    {cells k packetWidth : ℕ} (cellNumber : (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin cells)
    (vf : (boundaryShape S (d+1) T).sites ≤ 2^(60*logWidth r n)) (cf : cells ≤ 2^k)
    (hg : 0 < inputBlockWidth r n (Fintype.card (Cube D)) d) (short : inputBlockWidth r n (Fintype.card (Cube D)) d ≤ ell)
    (extend : 60*logWidth r n ≤ packetWidth)
    (dir : Directory.Layout) (number : e.Entry → ℕ) (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (ownerFits : k ≤ packetWidth)
local notation3 (prettyPrint := false) "publicDir" => {dir with sites := tiles, entries := J}
local notation3 (prettyPrint := false) "boxes₁" => scheduledBoxes publicDir rfl number sitePos
local notation3 (prettyPrint := false) "old₁" => (originalPins sitePos offs : Fin J → Fin (sh).sites)
local notation3 (prettyPrint := false) "schema₁" => (epochFmt).schema.append (Sewn.schema (2*(sh).edges+6*(R+1)*tiles) w)
local notation3 (prettyPrint := false) "final₁" => FinalTies.tieSchema ((sh).edges+4*(R+1)*tiles) ((R+1)*tiles) packetWidth

variable {qbits tagCap control : ℕ} (arena stride gap desc gadgets digits : ℕ) (controls : Fin control → Fin (2^packetWidth))
    (hs : ∀ j, (((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).tags j).length≤tagCap) (hf : ∀ j, ((FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth).tags j).length≤tagCap)
    (keyFits : 60*logWidth r n≤qbits) (sitesFit : (boundaryShape S (d+1) T).sites<2^qbits)
    (keysFit : cells+1<2^k) (sw : ∀ j, ((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).width j≤packetWidth)
    (pad : (roster (boundaryShape S (d+1) T).sites ((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))) (FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth)).length<2^qbits) (dest hdr : ℕ)

local notation3 (prettyPrint := false) "priv₁" => FinalReports.Spare.priv (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J)
local notation3 (prettyPrint := false) "reports₁" => FinalReports.Spare.reports (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J)
local notation3 (prettyPrint := false) "tpl₁" => template schema₁ final₁ boxes₁ hs hf priv₁ reports₁

open private oldWire from OAI.Computability.BorderVNP.PackedNativeDemandDestination

/-- The complete signed terminal emitter before choosing private verifier
assignments, a chart, a history index or any return from the native RAM.
Original ports use their static row ordinals, the spare cell is the default
owner, and each original key points to its signed descriptor-address column. -/
noncomputable abbrev frozenPacketEmitter :
    Frame ((σ ⊕ Fin reserve) ⊕ (epochFmt).Output (Boundary.Pins S (d+1) (boundaryShape S (d+1)) w T) (sh).sites w w)
      (Fin (signedGridOutputCount ((sh).edges+4*(R+1)*tiles) cells J ((R+1)*tiles) control
        (Total (tpl₁).publicDepth (tpl₁).chunkDepth)) × Fin packetWidth) :=
  signedGridEmitter (X := σ) (reserve := reserve) (Move := allowedMoves (Cube D) S.budget)
    actual (show 0 < tiles from Fintype.card_pos) count hg short sh (factorEnum D) cellNumber cf epochFmt id
    vf (@groupRow ((fan S)^T) tiles offs) (fun _ => copies*g₁) (attachedName offs copies) FinalTies.routePresent
    extend ownerFits old₁ controls boxes₁ arena stride gap desc gadgets digits
    (fun i => oldWire (FinalTies.sewnPresent (fieldSewParams actual axes d) FinalTies.routePresent i))
    (fun _ => true) (.inr true) hs hf keyFits sitesFit (Nat.lt_trans (Nat.lt_succ_self cells) keysFit)
    sw (fun _ => le_rfl) (fun _ => Fin.last cells) (fun j => .inl (.inr j)) pad
    (Retained.packetBase dest ((sh).edges+4*(R+1)*tiles) cells J ((R+1)*tiles) control) hdr

local notation3 (prettyPrint := false) "first" => frozenPacketEmitter (reserve := reserve) S G order position σ actual count
  cellNumber vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits controls hs hf keyFits sitesFit keysFit
  sw pad dest hdr
local notation3 (prettyPrint := false) "o₁" => signedGridOutputCount ((sh).edges+4*(R+1)*tiles) cells J ((R+1)*tiles)
  control (Total (tpl₁).publicDepth (tpl₁).chunkDepth)
local notation3 (prettyPrint := false) "pre" => TerminalCells.fields (Move := allowedMoves (Cube D) S.budget) (q := axes)
  (d := EnrichedOuter.depth S (d+1) T) (E := (sh).edges) vf cf (@groupRow ((fan S)^T) tiles offs) (fun _ => copies*g₁)
local notation3 (prettyPrint := false) "raw" => FieldExport.fields pre (fieldSewParams actual axes d) (attachedName offs copies)
local notation3 (prettyPrint := false) "route₀" => Retained.Terminal.route (X := σ) (reserve := reserve) epochFmt
local notation3 (prettyPrint := false) "extent₀" => Retained.Terminal.width (X := σ) (reserve := reserve) epochFmt true
local notation3 (prettyPrint := false) "primary" => withSewnFields (boundFrame (factorEnum D) cellNumber cf route₀ extent₀)
local notation3 (prettyPrint := false) "signedSource" => stagedSource raw primary
local notation3 (prettyPrint := false) "signedFields" => Fields.widenWidths (stagedFields raw) extend (Sum.inr false)

variable (bankLayout : CellBanks.Layout) (bundleBits : ℕ)
    (shapes : Fin ((fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d) → BottomReports.BundleSort.Shape)
local notation3 (prettyPrint := false) "banks" => ({ bankLayout with cells := cells } : CellBanks.Layout)
local notation3 (prettyPrint := false) "valid" => VPVNP.VerifierNetwork.Frame.initial (fun _ : Unit => Sum.inr true)
local notation3 (prettyPrint := false) "headers" => BottomReports.BundleSort.headerBanks banks signedFields bundleBits old₁
  desc gap shapes valid

/-- The complete geometry output consumed by the signed public preparation.
The existing cell packet keeps every address. The following two contiguous
banks give the native six-word bundle scanner its sorted payload and inverse
marker ranks. Their shape and their inputs are fixed before the public guess. -/
noncomputable abbrev frozenPacketWithBundles :
    Frame ((σ ⊕ Fin reserve) ⊕ (epochFmt).Output (Boundary.Pins S (d+1) (boundaryShape S (d+1)) w T) (sh).sites w w)
      (Fin (o₁+(2^bundleBits+2^bundleBits)) × Fin packetWidth) :=
  Retained.appendWords first ((headers).subst signedSource)

omit [Fintype Edge] in
/-- The native table can be compiled with the all-zero literal wiring before
its own emitted addresses are installed. Replacing the literal and the
interior wire map at this arity leaves the entire emitted frame equal. -/
theorem frozenPacketWithBundles_program
    (next : Wiring R r rTime rPins ell rInner n Wire) (program : next.program=actual.program) :
    frozenPacketWithBundles (reserve := reserve) S G order position σ next count cellNumber vf cf hg short
      extend dir number sitePos ownerFits arena stride gap desc gadgets digits controls hs hf keyFits sitesFit keysFit sw
      pad dest hdr bankLayout bundleBits shapes =
    frozenPacketWithBundles (reserve := reserve) S G order position σ actual count cellNumber vf cf hg short
      extend dir number sitePos ownerFits arena stride gap desc gadgets digits controls hs hf keyFits sitesFit keysFit sw
      pad dest hdr bankLayout bundleBits shapes := by
  cases actual
  cases next
  cases program
  rfl

omit [Fintype Edge] in
/-- Every complete native return retains the signed cell packet at its old
addresses and publishes the two actual stable header sort banks directly
after the packet's last word. Reading these arrays also applies when later
private cells reject. -/
theorem frozenPacketWithBundles_paths {Y : Type} [Fintype Y] {active guess time₂ hw : ℕ}
    (hist : Frame (σ ⊕ Y) ((epochFmt).Output (Boundary.Pins S (d+1) (boundaryShape S (d+1)) w T) (sh).sites w w ⊕ Unit))
    (ord : Y ≃ Fin active) (fit : active≤reserve) (x : σ → Bool) (word : Fin reserve → Bool)
    {code : Code} {pub : Arg → Word hw} {mac : TeamOpcode.Macros hw 8}
    {bank : RoutingISA.Bank hw} {mem : Memory hw} {ok : Prop} {resident : (Fin guess → Bool) → Memory hw → Prop}
    (paths : ProfilePaths code guess pub mac bank mem ok time₂ dest (emittedWords hist ord fit
      (frozenPacketWithBundles (reserve:=reserve) S G order position σ actual count cellNumber vf cf hg short extend
        dir number sitePos ownerFits arena stride gap desc gadgets digits controls hs hf keyFits sitesFit keysFit sw pad dest hdr
        bankLayout bundleBits shapes) x word) resident) :
    ProfilePaths code guess pub mac bank mem ok time₂ dest (emittedWords hist ord fit first x word) resident ∧
      ∀ (run : Returns code pub mac bank mem) (i : Fin (2^bundleBits+2^bundleBits)),
        let out := Retained.branch hist ord fit x word
        let headerInput := BottomReports.BundleSort.source cells bundleBits (BottomReports.BundleSort.geometryHeaders
          signedFields old₁ desc (BottomReports.BundleSort.bankConfig banks gap valid) shapes)
        readings run.val.2.2 (Retained.packetBase dest ((sh).edges+4*(R+1)*tiles) cells J ((R+1)*tiles) control+
          Total (tpl₁).publicDepth (tpl₁).chunkDepth + i.val) =
            value (fun z => (CellPacketGeometry.geometry headerInput).eval ((signedSource).eval out) (.inl (i,z))) := by
  obtain ⟨ordinary,headersOut⟩ := ProfilePaths.split_headerBanks hist ord fit x word first signedSource banks signedFields
    old₁ desc gap shapes valid paths
  refine ⟨ordinary,fun run i => ?_⟩
  have addr : Retained.packetBase dest ((sh).edges+4*(R+1)*tiles) cells J ((R+1)*tiles) control+
      Total (tpl₁).publicDepth (tpl₁).chunkDepth = dest+o₁ := by
    dsimp only [signedGridOutputCount,Retained.packetBase,RoutingOutputs.controlsBase,RoutingOutputs.bases,RoutingOutputs.count]
    omega
  rw [addr]
  exact headersOut run i

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenEmitterWiring.lean
section

/-! # Fixing the emitted gate list before the physical literals are chosen -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open TerminalCells FieldExport GridHosts Diagonal.ExternalSew.RowTrace Packing.CellAddressCircuit Packing.SewnField
open scoped Classical BorderVNP.Epoch.Cube
open CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.History.Native CellPacketGeometry.LiveWords
open Packing.CellAddresses Packing.CellAddressPhysical Packing.RoutingOutputs CellSparse.Packet
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator ParseBatchSort
attribute [local instance] portFintype
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {n r d T copies : ℕ}
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (σ : Type) [Fintype σ] {reserve : ℕ}
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d

local notation "w" => 60*logWidth r n
local notation "sh" => boundaryShape S (d+1) T
local notation "fmt" => Boundary.seedFormat G order position copies
local notation3 (prettyPrint := false) "epochFmt" => ProgramSchemas.epoch S (d+1) w fmt T
local notation "offs" => flatOffset (compiledOffset S (d+1)) T
local notation "J" => (fan S)^T * tiles
local notation "g₁" => inputBlockWidth r n axes d
variable {R rTime rPins ell rInner : ℕ} {Wire : Type}
    (actual : Wiring R r rTime rPins ell rInner n Wire) (count : (fan S)^T*copies=R+1)
    {cells k packetWidth : ℕ} (cellNumber : (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin cells)
    (vf : (boundaryShape S (d+1) T).sites ≤ 2^(60*logWidth r n)) (cf : cells ≤ 2^k)
    (hg : 0 < inputBlockWidth r n (Fintype.card (Cube D)) d) (short : inputBlockWidth r n (Fintype.card (Cube D)) d ≤ ell)
    (extend : 60*logWidth r n ≤ packetWidth)
    (dir : Directory.Layout) (number : e.Entry → ℕ) (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (ownerFits : k ≤ packetWidth)
local notation3 (prettyPrint := false) "publicDir" => {dir with sites := tiles, entries := J}
local notation3 (prettyPrint := false) "boxes₁" => scheduledBoxes publicDir rfl number sitePos
local notation3 (prettyPrint := false) "old₁" => (originalPins sitePos offs : Fin J → Fin (sh).sites)
local notation3 (prettyPrint := false) "schema₁" => (epochFmt).schema.append (Sewn.schema (2*(sh).edges+6*(R+1)*tiles) w)
local notation3 (prettyPrint := false) "final₁" => FinalTies.tieSchema ((sh).edges+4*(R+1)*tiles) ((R+1)*tiles) packetWidth

variable {qbits tagCap control : ℕ} (arena stride gap desc gadgets digits : ℕ) (controls : Fin control → Fin (2^packetWidth))
    (hs : ∀ j, (((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).tags j).length≤tagCap) (hf : ∀ j, ((FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth).tags j).length≤tagCap)
    (keyFits : 60*logWidth r n≤qbits) (sitesFit : (boundaryShape S (d+1) T).sites<2^qbits)
    (keysFit : cells+1<2^k) (sw : ∀ j, ((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).width j≤packetWidth)
    (pad : (roster (boundaryShape S (d+1) T).sites ((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))) (FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth)).length<2^qbits) (dest hdr : ℕ)

local notation3 (prettyPrint := false) "emitter" G' => frozenPacketEmitter (reserve := reserve) S G order position σ G'
  count cellNumber vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits controls
  hs hf keyFits sitesFit keysFit sw pad dest hdr

omit [Fintype Edge] in
/-- Every gate and output pin of the emitter is fixed before the late wiring is
filled. Changing its literal bits, pin alphabet or interior wire data preserves
the public program as long as the common validator prefix is the same. -/
theorem frozenPacketEmitter_congr_program {rPins' rInner' : ℕ} {Wire' : Type}
    (other : Wiring R r rTime rPins' ell rInner' n Wire') (same : other.program=actual.program) :
    (emitter other) = (emitter actual) := by
  cases actual with
  | mk program₁ literal₁ interior₁ fit₁ =>
    cases other with
    | mk program₂ literal₂ interior₂ fit₂ =>
      change program₂=program₁ at same
      subst program₂
      rfl

variable (bankLayout : CellBanks.Layout) (bundleBits : ℕ)
    (shapes : Fin ((fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d) → BottomReports.BundleSort.Shape)
local notation3 (prettyPrint := false) "allWords" G' => frozenPacketWithBundles (reserve := reserve) S G order position σ G'
  count cellNumber vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits controls
  hs hf keyFits sitesFit keysFit sw pad dest hdr bankLayout bundleBits shapes

omit [Fintype Edge] in
/-- Both appended sorted banks and the primary cell program can be frozen
before filling any task or valuation literal. The pin alphabet and the type
of private wires may also change when the final wiring is deployed. -/
theorem frozenPacketWithBundles_congr_program {rPins' rInner' : ℕ} {Wire' : Type}
    (other : Wiring R r rTime rPins' ell rInner' n Wire') (same : other.program=actual.program) :
    (allWords other) = (allWords actual) := by
  cases actual with
  | mk program₁ literal₁ interior₁ fit₁ =>
    cases other with
    | mk program₂ literal₂ interior₂ fit₂ =>
      change program₂=program₁ at same
      subst program₂
      rfl

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenOriginalCellOwner.lean
section

/-! # Original delivery keys in the signed native packet's real cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse CellSparse.Packet CellSparse.Packet.Source Packing.Inherited FrozenTape SiteWords LiveWords

/-- The opaque keys of an arbitrary native directory with the mixed scheduled roster
are exactly the entries at the corresponding real cell. Public paid-factor boxes
may occur on all other anchor rows. -/
theorem directory_original_owner {a C cap d t J : ℕ} {R B U V E : Type}
    (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box (Fin J)))
    (sh : ∀ r, (S.tags r).length ≤ cap) (lh : ∀ r, (L.tags r).length ≤ cap)
    (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
    (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C)
    (off box : Fin a → ℕ) (entry : Fin J ↪ Fin a) (known : Fin a → List (List Factor))
    (rosterEq : boxes = originalBoxes entry known) (c : Fin C) (j : Fin J) :
    Sum.inr j ∈ (directory S L boxes sh lh priv rep args x y cells off box).cellBoxes c.castSucc ↔
      cells (entry j) = c := by
  subst boxes
  rw [← originalDelivery_mem S L entry known sh lh priv rep args x y cells off box c j,
    List.mem_filterMap]
  constructor
  · intro h
    exact ⟨.inr j,h,rfl⟩
  · rintro ⟨b,h,read⟩
    cases b with
    | inl _ => cases read
    | inr b => cases read; exact h

end CellPacketGeometry.History

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open TerminalCells FieldExport GridHosts Diagonal.ExternalSew.RowTrace Packing.CellAddressCircuit Packing.SewnField
open scoped Classical BorderVNP.Epoch.Cube
open CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.History.Native CellPacketGeometry.LiveWords
open Packing.CellAddresses Packing.CellAddressPhysical Packing.RoutingOutputs CellSparse.Packet SiteWords
set_option quotPrecheck false
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator ParseBatchSort
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {state : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "w" => 60*logWidth r n
local notation "V" => CoverScale.sites (Cube D) (d+1)
local notation "extent" => copies*GridHosts.inputBlockWidth r n axes d
local notation "header" => WorkWords.grouped V extent
local notation "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "geom" => (plan.execute G order position σ).choose.eval x
local notation3 (prettyPrint := false) "old₀" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geom
local notation3 "fmt" => Boundary.seedFormat G order position copies
local notation3 "source" => plan.frozenStart G order position σ

local notation3 (prettyPrint := false) "seed₀" => plan.frozenLeaf G order position W tag sites edges ports table x

variable (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < m)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ)

local notation3 "compiled" => plan.compiled
local notation3 (prettyPrint := false) "steps" => (compiled).tapeSteps fmt header key wr hm
local notation3 (prettyPrint := false) "names" => (compiled).privateSiteRows key seeds


variable {reserve : ℕ} (widths : ℕ → ℕ)
    (ord : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) j ≃ Fin (widths j))
    (fit : broadcastWidth (fan S) widths T ≤ reserve)

local notation3 (prettyPrint := false) "epochFormat" => ProgramSchemas.epoch S (d+1) w fmt T
local notation3 (prettyPrint := false) "aug" => compile steps T le_rfl (repeatLeaf (fan S) source T)
local notation3 (prettyPrint := false) "base" => (plan.execute G order position σ).choose


variable {R rTime rPins ell rInner : ℕ} {Wire : Type}
    (actual : Wiring R r rTime rPins ell rInner n Wire) (count : (fan S)^T*copies=R+1)
    {cells k packetWidth : ℕ} (cellNumber : (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin cells)
    (vf : (boundaryShape S (d+1) T).sites ≤ 2^(60*logWidth r n)) (cf : cells ≤ 2^k)
    (hg : 0 < inputBlockWidth r n (Fintype.card (Cube D)) d) (short : inputBlockWidth r n (Fintype.card (Cube D)) d ≤ ell)
    (pw : copies*inputBlockWidth r n (Fintype.card (Cube D)) d < 2^(60*logWidth r n))
    (extend : 60*logWidth r n ≤ packetWidth) (room : 15*(S.publicProgramFactor^T*initialMass (D:=D) n r d copies headerFactor) < 2^(60*logWidth r n))
    (hook : Compiled.HookRoom S T (60*logWidth r n) (initialMass (D:=D) n r d copies headerFactor))
    (q : (packHistory (plan.frozenLeaf G order position W tag sites edges ports table x) plan.compiled.machine.epoch T).Index)

local notation3 (prettyPrint := false) "s₁" => ((packHistory seed₀ (compiled).machine.epoch T).term q).val
local notation3 (prettyPrint := false) "N₀" => (flattenPack T (s₁).pack).layout
local notation3 (prettyPrint := false) "code₁" => ((compiled).machine.nativeCode seed₀ base x rfl widths ord fit q).val
local notation3 (prettyPrint := false) "input₁" => Retained.branch aug (broadcastOrder (fan S) widths ord T) fit x code₁
local notation3 (prettyPrint := false) "prior₁" => (compiled).machine.terminalPrivatePrograms names number seed₀ old₀ q
local notation "offs" => flatOffset (compiledOffset S (d+1)) T
local notation "g₁" => inputBlockWidth r n axes d
local notation3 (prettyPrint := false) "p₁" => (⟨R,r,actual.program.length+rTime,ell,g₁,tiles⟩ : FieldExport.Params)
local notation3 (prettyPrint := false) "hp₁" => (⟨hg,short,gridRoom actual Fintype.card_pos⟩ : (p₁).Valid)
local notation3 (prettyPrint := false) "h₁" => attachedHosts actual Fintype.card_pos count N₀
local notation3 (prettyPrint := false) "lane₁" => groupedLane actual tiles Fintype.card_pos ((fan S)^T) copies count
local notation3 (prettyPrint := false) "edge₁" => mergedEdges p₁ hp₁ (s₁).rows.edge
local notation3 (prettyPrint := false) "port₁" => (finProdFinEquiv : FreeBlock R tiles ≃ Fin ((R+1)*tiles)).toEmbedding
local notation3 (prettyPrint := false) "oldPort" => Flat.portRows T (privatePorts S key T)
local notation3 (prettyPrint := false) "finalN" => finalLayout p₁ h₁
local notation3 (prettyPrint := false) "cells₁" => fun v => cellNumber (reduceMove (EnrichedOuter.depth S (d+1) T) ((s₁).route.origin v))
local notation3 (prettyPrint := false) "F₀" => TerminalCells.fields (Move := allowedMoves (Cube D) S.budget) (q := axes)
  (d := EnrichedOuter.depth S (d+1) T) (E := (boundaryShape S (d+1) T).edges) vf cf (@groupRow ((fan S)^T) tiles offs)
  (fun _ => copies*g₁)
local notation3 (prettyPrint := false) "route₁" => Retained.Terminal.route (X := σ) (reserve := reserve) epochFormat
local notation3 (prettyPrint := false) "ext₁" => Retained.Terminal.width (X := σ) (reserve := reserve) epochFormat true
local notation3 (prettyPrint := false) "source₁" => withSewnFields (boundFrame (factorEnum D) cellNumber cf route₁ ext₁)
local notation3 (prettyPrint := false) "F₁" => FieldExport.fields F₀ p₁ (attachedName offs copies)
local notation3 (prettyPrint := false) "source₂" => stagedSource F₁ source₁
local notation3 (prettyPrint := false) "F₂" => Fields.widenWidths (stagedFields F₁) extend (Sum.inr false)
local notation3 (prettyPrint := false) "hist₁" => stagedHistory (Sewn.terminalHistory epochFormat (F₀).sites
  (Grid.physicalOperands actual Fintype.card_pos count hg short F₀ (attachedName offs copies) FinalTies.routePresent))
local notation3 (prettyPrint := false) "saved₁" => (Retained.Terminal.saved epochFormat).eval input₁
local notation3 (prettyPrint := false) "rawState" => sewnPrograms N₀ lane₁ (h₁).bundle (fun _ : FreeBlock R tiles => g₁)
    (freeLane hg (gridRoom actual Fintype.card_pos)) (h₁).groupOwner ((h₁).groupAligned hg (gridRoom actual Fintype.card_pos))
    (s₁).rows.edge oldPort edge₁ port₁ prior₁
local notation3 (prettyPrint := false) "scp" => (epochFormat).schema.append
  (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*tiles) w)

open private oldWire from OAI.Computability.BorderVNP.PackedNativeDemandDestination
variable (dir : Directory.Layout) (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (cellPos : 0 < cells)
local notation "H₁" => boundaryShape S (d+1) T
local notation "J₁" => (fan S)^T*tiles
local notation "live₁" => (R+1)*tiles
local notation "actualShape" => (⟨(H₁).sites,(H₁).edges+(p₁).slots⟩ : Shape)
local notation3 (prettyPrint := false) "publicDir" => {dir with sites := tiles, entries := J₁}
local notation3 (prettyPrint := false) "boxes₁" => scheduledBoxes publicDir rfl number sitePos
local notation3 (prettyPrint := false) "old₁" => (originalPins sitePos offs : Fin J₁ → Fin (H₁).sites)
local notation3 (prettyPrint := false) "occupied₁" => fun i => oldWire (FinalTies.sewnPresent p₁ FinalTies.routePresent i)
variable {tagCap : ℕ} (arena stride gap desc gadgets digits : ℕ)
local notation3 (prettyPrint := false) "final₁" => FinalTies.tieSchema ((H₁).edges+(p₁).slots) live₁ packetWidth
local notation3 (prettyPrint := false) "priv₁" => FinalReports.Spare.priv (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J₁)
local notation3 (prettyPrint := false) "reports₁" => FinalReports.Spare.reports (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J₁)
local notation3 (prettyPrint := false) "signed₁" => SignedFields.liveFrame F₂ boxes₁ old₁ arena stride gap desc gadgets digits
local notation3 (prettyPrint := false) "feeds₁" => Terminal.feeds (s:=actualShape) F₂ occupied₁ (fun _ => true) boxes₁ hist₁ signed₁ (.inr true)
variable (hs : ∀ j, (((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).tags j).length≤tagCap) (hf : ∀ j, ((FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth).tags j).length≤tagCap)
local notation3 (prettyPrint := false) "read₁" => Sum.elim ((source₂).eval input₁) saved₁
local notation3 (prettyPrint := false) "cell₁" => TerminalTable.cell F₂ cellPos ((source₂).eval input₁)
local notation3 (prettyPrint := false) "bit₁" => TerminalTable.bitStart F₂ ((source₂).eval input₁)
local notation3 (prettyPrint := false) "box₁" => TerminalTable.boxStart F₂ boxes₁ cellPos ((source₂).eval input₁)
local notation3 (prettyPrint := false) "args₁" => (feeds₁).arguments read₁
local notation3 (prettyPrint := false) "directory₁" => directory scp final₁ boxes₁ hs hf priv₁ reports₁
  args₁ ((hist₁).eval read₁) ((feeds₁).binding.eval read₁) cell₁ bit₁ box₁

local notation3 (prettyPrint := false) "original" => originalDescriptionRows (compiled).machine seed₀ q publicDir rfl order

local notation3 (prettyPrint := false) "entry₁" => (original).trans (s₁).rows.site
local notation3 (prettyPrint := false) "known₁" => historyRoster S (d+1) number (fun _ => []) T

/-- The mixed scheduled roster and its decoded host cells on the actual frozen word. -/
abbrev FrozenOriginalInputs : Prop :=
    boxes₁ = originalBoxes entry₁ known₁ ∧
      ∀ j : Fin J₁, cell₁ (entry₁ j) = cells₁ (original j)

/-- All original-box memberships in the real published native directory. -/
abbrev FrozenOriginalReceivers : Prop :=
    ∀ c : Fin cells, ∀ j : Fin J₁, Sum.inr j ∈ (directory₁).cellBoxes c.castSucc ↔ cells₁ (original j) = c

include seeds count hg short pw room hook in
/-- The actual frozen word implements both inputs to the private-box receiver.
Its mixed roster uses the true retained-site embedding, and the terminal field
decodes each embedded row at the geometric cell used by the signed bank. -/
theorem frozen_prepared_original_inputs :
    boxes₁ = originalBoxes entry₁ known₁ ∧
      ∀ j : Fin J₁, cell₁ (entry₁ j) = cells₁ (original j) := by
  refine ⟨scheduledBoxes_eq publicDir plan.compiled seed₀ rfl order (fun _ => rfl)
    (Boundary.seedState_rows S G d order position copies table geom).1 q number sitePos,?_⟩
  have physical := (plan.frozen_signed_packet_geometry G order position W tag sites edges ports table x
    wr hm seeds number widths ord fit actual count cellNumber vf cf hg short pw extend room hook q).2.1
  intro j
  exact TerminalTable.cell_live F₂ finalN cells₁ (s₁).rows.site edge₁ port₁ (fun v => (rawState v).program)
    cellPos physical (original j)

include seeds pw room hook in
/-- On the native word for this history, the prepared directory places the key of
each original private description in precisely the cell of its actual retained site. -/
theorem frozen_prepared_original_receiver (c : Fin cells) (j : Fin J₁) :
    Sum.inr j ∈ (directory₁).cellBoxes c.castSucc ↔ cells₁ (original j) = c := by
  have inputs := plan.frozen_prepared_original_inputs G order position W tag sites edges ports table x
    wr hm seeds number widths ord fit actual count cellNumber vf cf hg short pw extend room hook q dir sitePos cellPos
  have mem := directory_original_owner scp final₁ boxes₁ hs hf priv₁ reports₁ args₁
    ((hist₁).eval read₁) ((feeds₁).binding.eval read₁) cell₁ bit₁ box₁ entry₁ known₁ inputs.1 c j
  exact mem.trans (congrArg (· = c) (inputs.2 j)).to_iff

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedReportCableTransport.lean
section

/-! # Reindexing the issued report fields to the native cable rectangle

The geometry export counts the sewn cables in its own sparse array.  The signed
arena reserves that same number of cable rows.  Transport along this equality
preserves the branch representation and the absolute addresses of its output.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Crossing CellAddressCircuit CellAddressPhysical VPVNP.VerifierNetwork

variable {s m m' n C d k w : ℕ} {σ : Type*} {F : Fields s m n C d k w σ}

/-- Transport of the cable rectangle preserves the entire embedding of cell codes. -/
@[simp] theorem CellAddressCircuit.Fields.castRect_cells (he : m = m') :
    (F.castRect rfl he).cells = F.cells := by
  subst m'
  rfl

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
    {cell : N.Site → Fin C} {aux : N.Site → ℕ} {sites : N.Site ↪ Fin s}
    {edges : N.Edge ↪ Fin m} {ports : P ↪ Fin n} {x : σ → Bool}

/-- Every actual cable keeps its ordinal and the transported fields represent
the same sites, endpoints, widths and holes. -/
theorem CellAddressPhysical.Represents.castCables (he : m = m')
    (h : Represents N cell aux sites edges ports F x) :
    Represents N cell aux sites (edges.trans (finCongr he).toEmbedding) ports (F.castRect rfl he) x := by
  subst m'
  exact h

namespace RoutingOutputs

open VPVNP.BurstRAM GeometryFrameEncoding ParseBatchSort DiagonalResidueRAM

variable [Fintype σ] {J A o W : ℕ} {old : Fin J → Fin s} {live : Fin A → Fin n} {origin : ℕ}

/-- The issued word-addressed RAM image is also the image of the reindexed fields. -/
theorem Image.castCables (he : m = m') {mem : ℕ → ℕ} (h : Image F old live x origin mem) :
    Image (F.castRect rfl he) old live x origin mem := by
  subst m'
  exact h

/-- The report's private staging and internal-wire views form exactly the
same output frame after the cable rectangle is reindexed. -/
theorem castCables_withPrivateViews (he : m = m') (rest : Frame σ (Outputs o w)) :
    withPrivateViews (F.castRect rfl he) old rest = withPrivateViews F old rest := by
  subst m'
  rfl

/-- Reuse the word receipt of the geometry program at every appended output,
including the absolute offset past the original triples and routing arrays. -/
theorem castCables_privateWords (he : m = m') {mem : ℕ → Word W} {rest : Frame σ (Outputs o w)}
    (h : ∀ i : Fin ((C+(J+C))+o),
      mem (origin+m*3+count m C J A+i.val) =
        word W (value fun j => (withPrivateViews F old rest).eval x (.inl (i,j)))) :
    ∀ i : Fin ((C+(J+C))+o), mem (origin+m'*3+count m' C J A+i.val) =
      word W (value fun j => (withPrivateViews (F.castRect rfl he) old rest).eval x (.inl (i,j))) := by
  subst m'
  exact h

end RoutingOutputs

end Packing

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedBundleHeaderCableTransport.lean
section

/-! # Transport of the sorted report headers to the allocated cable rectangle -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open CellAddressCircuit VPVNP.VerifierNetwork

variable {σ : Type*} [Fintype σ] {s m m' n C d k w J : ℕ}
    {F : Fields s m n C d k w σ}

/-- Reindexing the sparse cable rows preserves the full frame of original
report headers, including every operand supplied to the stable sorter. -/
theorem geometryHeaders_castCables (he : m = m') (old : Fin J → Fin s) (desc : ℕ)
    (cfg : Frame σ (Config C w)) (shape : Fin J → Shape) :
    geometryHeaders (F.castRect rfl he) old desc cfg shape = geometryHeaders F old desc cfg shape := by
  subst m'
  rfl

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI

end
