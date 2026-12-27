-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.CellPacketGeometryHistoryKeys
import OAI.Computability.BorderVNP.DiagonalSignedEmittedPrivateBudget
import OAI.Computability.BorderVNP.PackedBundleHeaderCableTransport

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/CellPacketGeometryOriginalInputs.lean
section

/-! # Inputs for the original private-box directory of a packed history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open Packing.Inherited FrozenTape SiteWords

/-- The two retained tape schemas and the input rows from which the packet
builder computes the directory of the original private boxes. -/
structure OriginalGeometry (entries cells : ℕ) where
  /-- Number of original site rows, including public site rows. -/
  nr : ℕ
  /-- Common upper bound on tags per tape row. -/
  cap : ℕ
  /-- Number of pin bits for each first-tape input. -/
  oldWidth : ℕ
  /-- Number of pin bits for each final binding input. -/
  tieWidth : ℕ
  /-- Type of row indices in the first tape schema. -/
  OldAT : Type
  /-- Type of input indices in the first tape schema. -/
  OldBT : Type
  /-- Type of row indices in the final binding schema. -/
  TieAT : Type
  /-- Type of input indices in the final binding schema. -/
  TieBT : Type
  /-- Arguments used by the cell-size and report columns. -/
  Scope : Type
  /-- Schema of the retained history rows. -/
  oldSchema : FrozenTape.Schema OldAT OldBT
  /-- Schema of the final binding rows. -/
  tieSchema : FrozenTape.Schema TieAT TieBT
  /-- Original site row occupied by each private transmission entry. -/
  inputEntry : Fin entries ↪ Fin nr
  /-- Public factor tables stored at the other original site rows. -/
  known : Fin nr → List (List CellSparse.Factor)
  /-- Every retained history row fits the common tag bound. -/
  oldCap : ∀ j, (oldSchema.tags j).length ≤ cap
  /-- Every final binding row fits the common tag bound. -/
  tieCap : ∀ j, (tieSchema.tags j).length ≤ cap
  /-- Source argument for the private-wire count at each cell. -/
  privateArgs : Fin (cells + 1) → Scope
  /-- Source arguments for the report digits at each cell. -/
  reportArgs : Fin (cells + 1) → List (List Scope)
  /-- Numeric value of a source argument. -/
  geometryArg : Scope → ℕ
  /-- Input assignment for the retained history rows. -/
  oldPins : Pins OldAT OldBT oldWidth → Bool
  /-- Input assignment for the final binding rows. -/
  tiePins : Pins TieAT TieBT tieWidth → Bool
  /-- Receiving cell of each original site row. -/
  originCell : Fin nr → Fin cells
  /-- Wire displacement for shifting the retained rows at each site. -/
  oldOff : Fin nr → ℕ
  /-- Box displacement for rebasing the retained rows at each site. -/
  oldBox : Fin nr → ℕ

/-- Build the packet directory, using the original transmission embedding to
distinguish a private box from a public table on each input row. -/
noncomputable def OriginalGeometry.directory {entries cells : ℕ} (g : OriginalGeometry entries cells) :
    SiteWords.Directory (Fin (roster g.nr g.oldSchema g.tieSchema).length) (Fin entries) (cells + 1) :=
  History.directory g.oldSchema g.tieSchema (originalBoxes g.inputEntry g.known) g.oldCap g.tieCap
    g.privateArgs g.reportArgs g.geometryArg g.oldPins g.tiePins g.originCell g.oldOff g.oldBox

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenOriginalGeometryData.lean
section

/-! # All original directory operands on one frozen history -/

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

local_atom "axes" => Fintype.card (Cube D)
local_atom "tiles" => GridHosts.tileCount axes d
local_atom "w" => 60*logWidth r n
local_atom "V" => CoverScale.sites (Cube D) (d+1)
local_atom "extent" => copies*GridHosts.inputBlockWidth r n axes d
local_atom "header" => WorkWords.grouped V extent
local_atom "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local_atom "geom" => (plan.execute G order position σ).choose.eval x
local_atom "old₀" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geom
local notation3 "fmt" => Boundary.seedFormat G order position copies
local notation3 "source" => plan.frozenStart G order position σ

local_atom "seed₀" => plan.frozenLeaf G order position W tag sites edges ports table x

variable (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < m)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ)

local notation3 "compiled" => plan.compiled
local_atom "steps" => (compiled).tapeSteps fmt header key wr hm
local_atom "names" => (compiled).privateSiteRows key seeds


variable {reserve : ℕ} (widths : ℕ → ℕ)
    (ord : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) j ≃ Fin (widths j))
    (fit : broadcastWidth (fan S) widths T ≤ reserve)

local_atom "epochFormat" => ProgramSchemas.epoch S (d+1) w fmt T
local_atom "aug" => compile steps T le_rfl (repeatLeaf (fan S) source T)
local_atom "base" => (plan.execute G order position σ).choose


variable {R rTime rPins ell rInner : ℕ} {Wire : Type}
    (actual : Wiring R r rTime rPins ell rInner n Wire) (count : (fan S)^T*copies=R+1)
    {cells k packetWidth : ℕ} (cellNumber : (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin cells)
    (vf : (boundaryShape S (d+1) T).sites ≤ 2^(60*logWidth r n)) (cf : cells ≤ 2^k)
    (hg : 0 < inputBlockWidth r n (Fintype.card (Cube D)) d) (short : inputBlockWidth r n (Fintype.card (Cube D)) d ≤ ell)
    (pw : copies*inputBlockWidth r n (Fintype.card (Cube D)) d < 2^(60*logWidth r n))
    (extend : 60*logWidth r n ≤ packetWidth) (room : 15*(S.publicProgramFactor^T*initialMass (D:=D) n r d copies headerFactor) < 2^(60*logWidth r n))
    (hook : Compiled.HookRoom S T (60*logWidth r n) (initialMass (D:=D) n r d copies headerFactor))
    (q : (packHistory (plan.frozenLeaf G order position W tag sites edges ports table x) plan.compiled.machine.epoch T).Index)

local_atom "s₁" => ((packHistory seed₀ (compiled).machine.epoch T).term q).val
local_atom "N₀" => (flattenPack T (s₁).pack).layout
local_atom "code₁" => ((compiled).machine.nativeCode seed₀ base x rfl widths ord fit q).val
local_atom "input₁" => Retained.branch aug (broadcastOrder (fan S) widths ord T) fit x code₁
local_atom "prior₁" => (compiled).machine.terminalPrivatePrograms names number seed₀ old₀ q
local_atom "offs" => flatOffset (compiledOffset S (d+1)) T
local_atom "g₁" => inputBlockWidth r n axes d
local_atom "p₁" => (⟨R,r,actual.program.length+rTime,ell,g₁,tiles⟩ : FieldExport.Params)
local_atom "hp₁" => (⟨hg,short,gridRoom actual Fintype.card_pos⟩ : (p₁).Valid)
local_atom "h₁" => attachedHosts actual Fintype.card_pos count N₀
local_atom "lane₁" => groupedLane actual tiles Fintype.card_pos ((fan S)^T) copies count
local_atom "edge₁" => mergedEdges p₁ hp₁ (s₁).rows.edge
local_atom "port₁" => (finProdFinEquiv : FreeBlock R tiles ≃ Fin ((R+1)*tiles)).toEmbedding
local_atom "oldPort" => Flat.portRows T (privatePorts S key T)
local_atom "finalN" => finalLayout p₁ h₁
local_atom "cells₁" => fun v => cellNumber (reduceMove (EnrichedOuter.depth S (d+1) T) ((s₁).route.origin v))
local_atom "F₀" => TerminalCells.fields (Move := allowedMoves (Cube D) S.budget) (q := axes)
  (d := EnrichedOuter.depth S (d+1) T) (E := (boundaryShape S (d+1) T).edges) vf cf (@groupRow ((fan S)^T) tiles offs)
  (fun _ => copies*g₁)
local_atom "route₁" => Retained.Terminal.route (X := σ) (reserve := reserve) epochFormat
local_atom "ext₁" => Retained.Terminal.width (X := σ) (reserve := reserve) epochFormat true
local_atom "source₁" => withSewnFields (boundFrame (factorEnum D) cellNumber cf route₁ ext₁)
local_atom "F₁" => FieldExport.fields F₀ p₁ (attachedName offs copies)
local_atom "source₂" => stagedSource F₁ source₁
local_atom "F₂" => Fields.widenWidths (stagedFields F₁) extend (Sum.inr false)
local_atom "hist₁" => stagedHistory (Sewn.terminalHistory epochFormat (F₀).sites
  (Grid.physicalOperands actual Fintype.card_pos count hg short F₀ (attachedName offs copies) FinalTies.routePresent))
local_atom "saved₁" => (Retained.Terminal.saved epochFormat).eval input₁
local_atom "rawState" => sewnPrograms N₀ lane₁ (h₁).bundle (fun _ : FreeBlock R tiles => g₁)
    (freeLane hg (gridRoom actual Fintype.card_pos)) (h₁).groupOwner ((h₁).groupAligned hg (gridRoom actual Fintype.card_pos))
    (s₁).rows.edge oldPort edge₁ port₁ prior₁
local_atom "scp" => (epochFormat).schema.append
  (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*tiles) w)

open private oldWire from OAI.Computability.BorderVNP.PackedNativeDemandDestination
variable (dir : Directory.Layout) (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (cellPos : 0 < cells)
local_atom "H₁" => boundaryShape S (d+1) T
local_atom "J₁" => (fan S)^T*tiles
local_atom "live₁" => (R+1)*tiles
local_atom "actualShape" => (⟨(H₁).sites,(H₁).edges+(p₁).slots⟩ : Shape)
local_atom "publicDir" => {dir with sites := tiles, entries := J₁}
local_atom "boxes₁" => scheduledBoxes publicDir rfl number sitePos
local_atom "old₁" => (originalPins sitePos offs : Fin J₁ → Fin (H₁).sites)
local_atom "occupied₁" => fun i => oldWire (FinalTies.sewnPresent p₁ FinalTies.routePresent i)
variable {tagCap : ℕ} (arena stride gap desc gadgets digits : ℕ)
local_atom "final₁" => FinalTies.tieSchema ((H₁).edges+(p₁).slots) live₁ packetWidth
local_atom "priv₁" => FinalReports.Spare.priv (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J₁)
local_atom "reports₁" => FinalReports.Spare.reports (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J₁)
local_atom "signed₁" => SignedFields.liveFrame F₂ boxes₁ old₁ arena stride gap desc gadgets digits
local_atom "feeds₁" => Terminal.feeds (s:=actualShape) F₂ occupied₁ (fun _ => true) boxes₁ hist₁ signed₁ (.inr true)
variable (hs : ∀ j, (((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).tags j).length≤tagCap) (hf : ∀ j, ((FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth).tags j).length≤tagCap)
local_atom "read₁" => Sum.elim ((source₂).eval input₁) saved₁
local_atom "cell₁" => TerminalTable.cell F₂ cellPos ((source₂).eval input₁)
local_atom "bit₁" => TerminalTable.bitStart F₂ ((source₂).eval input₁)
local_atom "box₁" => TerminalTable.boxStart F₂ boxes₁ cellPos ((source₂).eval input₁)
local_atom "args₁" => (feeds₁).arguments read₁
local_atom "directory₁" => directory scp final₁ boxes₁ hs hf priv₁ reports₁
  args₁ ((hist₁).eval read₁) ((feeds₁).binding.eval read₁) cell₁ bit₁ box₁

local_atom "original" => originalDescriptionRows (compiled).machine seed₀ q publicDir rfl order

local_atom "entry₁" => (original).trans (s₁).rows.site
local_atom "known₁" => historyRoster S (d+1) number (fun _ => []) T

/-- The historical and final schemas, their original embedded anchor rows,
and the previously returned address and geometry fields of this history. -/
noncomputable def issuedOriginalGeometry : CellPacketGeometry.History.OriginalGeometry J₁ cells where
  nr := (H₁).sites
  cap := tagCap
  oldWidth := _
  tieWidth := _
  OldAT := _
  OldBT := _
  TieAT := _
  TieBT := _
  Scope := _
  oldSchema := scp
  tieSchema := final₁
  inputEntry := entry₁
  known := known₁
  oldCap := hs
  tieCap := hf
  privateArgs := priv₁
  reportArgs := reports₁
  geometryArg := args₁
  oldPins := (hist₁).eval read₁
  tiePins := (feeds₁).binding.eval read₁
  originCell := cell₁
  oldOff := bit₁
  oldBox := box₁

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenOriginalDirectoryTransport.lean
section

/-! # Transporting evidence on the original cell directory -/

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

local_atom "axes" => Fintype.card (Cube D)
local_atom "tiles" => GridHosts.tileCount axes d
local_atom "w" => 60*logWidth r n
local_atom "V" => CoverScale.sites (Cube D) (d+1)
local_atom "extent" => copies*GridHosts.inputBlockWidth r n axes d
local_atom "header" => WorkWords.grouped V extent
local_atom "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local_atom "geom" => (plan.execute G order position σ).choose.eval x
local_atom "old₀" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geom
local notation3 "fmt" => Boundary.seedFormat G order position copies
local notation3 "source" => plan.frozenStart G order position σ

local_atom "seed₀" => plan.frozenLeaf G order position W tag sites edges ports table x

variable (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < m)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ)

local notation3 "compiled" => plan.compiled
local_atom "steps" => (compiled).tapeSteps fmt header key wr hm
local_atom "names" => (compiled).privateSiteRows key seeds


variable {reserve : ℕ} (widths : ℕ → ℕ)
    (ord : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) j ≃ Fin (widths j))
    (fit : broadcastWidth (fan S) widths T ≤ reserve)

local_atom "epochFormat" => ProgramSchemas.epoch S (d+1) w fmt T
local_atom "aug" => compile steps T le_rfl (repeatLeaf (fan S) source T)
local_atom "base" => (plan.execute G order position σ).choose


variable {R rTime rPins ell rInner : ℕ} {Wire : Type}
    (actual : Wiring R r rTime rPins ell rInner n Wire) (count : (fan S)^T*copies=R+1)
    {cells k packetWidth : ℕ} (cellNumber : (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin cells)
    (vf : (boundaryShape S (d+1) T).sites ≤ 2^(60*logWidth r n)) (cf : cells ≤ 2^k)
    (hg : 0 < inputBlockWidth r n (Fintype.card (Cube D)) d) (short : inputBlockWidth r n (Fintype.card (Cube D)) d ≤ ell)
    (pw : copies*inputBlockWidth r n (Fintype.card (Cube D)) d < 2^(60*logWidth r n))
    (extend : 60*logWidth r n ≤ packetWidth) (room : 15*(S.publicProgramFactor^T*initialMass (D:=D) n r d copies headerFactor) < 2^(60*logWidth r n))
    (hook : Compiled.HookRoom S T (60*logWidth r n) (initialMass (D:=D) n r d copies headerFactor))
    (q : (packHistory (plan.frozenLeaf G order position W tag sites edges ports table x) plan.compiled.machine.epoch T).Index)

local_atom "s₁" => ((packHistory seed₀ (compiled).machine.epoch T).term q).val
local_atom "N₀" => (flattenPack T (s₁).pack).layout
local_atom "code₁" => ((compiled).machine.nativeCode seed₀ base x rfl widths ord fit q).val
local_atom "input₁" => Retained.branch aug (broadcastOrder (fan S) widths ord T) fit x code₁
local_atom "prior₁" => (compiled).machine.terminalPrivatePrograms names number seed₀ old₀ q
local_atom "offs" => flatOffset (compiledOffset S (d+1)) T
local_atom "g₁" => inputBlockWidth r n axes d
local_atom "p₁" => (⟨R,r,actual.program.length+rTime,ell,g₁,tiles⟩ : FieldExport.Params)
local_atom "hp₁" => (⟨hg,short,gridRoom actual Fintype.card_pos⟩ : (p₁).Valid)
local_atom "h₁" => attachedHosts actual Fintype.card_pos count N₀
local_atom "lane₁" => groupedLane actual tiles Fintype.card_pos ((fan S)^T) copies count
local_atom "edge₁" => mergedEdges p₁ hp₁ (s₁).rows.edge
local_atom "port₁" => (finProdFinEquiv : FreeBlock R tiles ≃ Fin ((R+1)*tiles)).toEmbedding
local_atom "oldPort" => Flat.portRows T (privatePorts S key T)
local_atom "finalN" => finalLayout p₁ h₁
local_atom "cells₁" => fun v => cellNumber (reduceMove (EnrichedOuter.depth S (d+1) T) ((s₁).route.origin v))
local_atom "F₀" => TerminalCells.fields (Move := allowedMoves (Cube D) S.budget) (q := axes)
  (d := EnrichedOuter.depth S (d+1) T) (E := (boundaryShape S (d+1) T).edges) vf cf (@groupRow ((fan S)^T) tiles offs)
  (fun _ => copies*g₁)
local_atom "route₁" => Retained.Terminal.route (X := σ) (reserve := reserve) epochFormat
local_atom "ext₁" => Retained.Terminal.width (X := σ) (reserve := reserve) epochFormat true
local_atom "source₁" => withSewnFields (boundFrame (factorEnum D) cellNumber cf route₁ ext₁)
local_atom "F₁" => FieldExport.fields F₀ p₁ (attachedName offs copies)
local_atom "source₂" => stagedSource F₁ source₁
local_atom "F₂" => Fields.widenWidths (stagedFields F₁) extend (Sum.inr false)
local_atom "hist₁" => stagedHistory (Sewn.terminalHistory epochFormat (F₀).sites
  (Grid.physicalOperands actual Fintype.card_pos count hg short F₀ (attachedName offs copies) FinalTies.routePresent))
local_atom "saved₁" => (Retained.Terminal.saved epochFormat).eval input₁
local_atom "rawState" => sewnPrograms N₀ lane₁ (h₁).bundle (fun _ : FreeBlock R tiles => g₁)
    (freeLane hg (gridRoom actual Fintype.card_pos)) (h₁).groupOwner ((h₁).groupAligned hg (gridRoom actual Fintype.card_pos))
    (s₁).rows.edge oldPort edge₁ port₁ prior₁
local_atom "scp" => (epochFormat).schema.append
  (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*tiles) w)

open private oldWire from OAI.Computability.BorderVNP.PackedNativeDemandDestination
variable (dir : Directory.Layout) (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (cellPos : 0 < cells)
local_atom "H₁" => boundaryShape S (d+1) T
local_atom "J₁" => (fan S)^T*tiles
local_atom "live₁" => (R+1)*tiles
local_atom "actualShape" => (⟨(H₁).sites,(H₁).edges+(p₁).slots⟩ : Shape)
local_atom "publicDir" => {dir with sites := tiles, entries := J₁}
local_atom "boxes₁" => scheduledBoxes publicDir rfl number sitePos
local_atom "old₁" => (originalPins sitePos offs : Fin J₁ → Fin (H₁).sites)
local_atom "occupied₁" => fun i => oldWire (FinalTies.sewnPresent p₁ FinalTies.routePresent i)
variable {tagCap : ℕ} (arena stride gap desc gadgets digits : ℕ)
local_atom "final₁" => FinalTies.tieSchema ((H₁).edges+(p₁).slots) live₁ packetWidth
local_atom "priv₁" => FinalReports.Spare.priv (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J₁)
local_atom "reports₁" => FinalReports.Spare.reports (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J₁)
local_atom "signed₁" => SignedFields.liveFrame F₂ boxes₁ old₁ arena stride gap desc gadgets digits
local_atom "feeds₁" => Terminal.feeds (s:=actualShape) F₂ occupied₁ (fun _ => true) boxes₁ hist₁ signed₁ (.inr true)
variable (hs : ∀ j, (((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).tags j).length≤tagCap) (hf : ∀ j, ((FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth).tags j).length≤tagCap)
local_atom "read₁" => Sum.elim ((source₂).eval input₁) saved₁
local_atom "cell₁" => TerminalTable.cell F₂ cellPos ((source₂).eval input₁)
local_atom "bit₁" => TerminalTable.bitStart F₂ ((source₂).eval input₁)
local_atom "box₁" => TerminalTable.boxStart F₂ boxes₁ cellPos ((source₂).eval input₁)
local_atom "args₁" => (feeds₁).arguments read₁
local_atom "directory₁" => directory scp final₁ boxes₁ hs hf priv₁ reports₁
  args₁ ((hist₁).eval read₁) ((feeds₁).binding.eval read₁) cell₁ bit₁ box₁

local_atom "original" => originalDescriptionRows (compiled).machine seed₀ q publicDir rfl order

local_atom "entry₁" => (original).trans (s₁).rows.site
local_atom "known₁" => historyRoster S (d+1) number (fun _ => []) T


local_atom "originalGeometry₁" => plan.issuedOriginalGeometry G order position W tag sites edges ports table x
  wr hm number widths ord fit actual count cellNumber vf cf hg short extend q dir sitePos cellPos
  arena stride gap desc gadgets digits hs hf
local notation3 (prettyPrint := false) "norm[" orig "]" => plan.originalIssuedDirectory G order position W tag sites edges
  ports table x wr hm number widths ord fit actual count cellNumber vf cf hg short extend q dir sitePos cellPos
  arena stride gap desc gadgets digits hs hf orig

attribute [local irreducible] roster directory List.length

set_option backward.isDefEq.respectTransparency true in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 6500000 in
/-- A property of the cell directory on the original geometric history is
equivalent to the same property after normalizing the emitted anchor rows.
The property may use the arity of either roster. -/
theorem original_directory_transport
    (originals : boxes₁ = originalBoxes entry₁ known₁)
    (P : ∀ {k : ℕ}, SiteWords.Directory (Fin k) (Fin J₁) (cells+1) → Prop) :
    (P (originalGeometry₁).directory ↔ P (norm[originals]).val) ∧
      (P (originalGeometry₁).directory ↔ P directory₁) := by
  have normalized : P (originalGeometry₁).directory ↔ P (norm[originals]).val := by
    dsimp only [issuedOriginalGeometry, OriginalGeometry.directory, originalIssuedDirectory]
    exact Iff.rfl
  refine ⟨normalized,normalized.trans ?_⟩
  exact (congrArg (fun d => P d) (norm[originals]).property.symm).to_iff

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/CellPacketGeometryOriginalReceiver.lean
section

/-! # Cell ownership in the directory of original inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

/-- An original site description appears exactly in the cell named by its
embedded source row. This statement also covers cells with no private box. -/
theorem OriginalGeometry.original_receiver {entries cells : ℕ} (g : OriginalGeometry entries cells)
    (c : Fin cells) (j : Fin entries) :
    Sum.inr j ∈ g.directory.cellBoxes c.castSucc ↔ g.originCell (g.inputEntry j)=c :=
  directory_original_owner g.oldSchema g.tieSchema (originalBoxes g.inputEntry g.known) g.oldCap g.tieCap
    g.privateArgs g.reportArgs g.geometryArg g.oldPins g.tiePins g.originCell g.oldOff g.oldBox
    g.inputEntry g.known rfl c j

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI

end
