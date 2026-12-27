-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.PackedBundleHeaderCableTransport
import OAI.Computability.BorderVNP.DiagonalFrozenReportSiteRoom
import OAI.Computability.BorderVNP.DiagonalCalendarPacketNumerals
import OAI.Computability.BorderVNP.DiagonalIssuedProfileHeader
import OAI.Computability.BorderVNP.DiagonalCalendarSourceCellMarks
import OAI.Computability.BorderVNP.DiagonalEmittedReportFrame
import OAI.Computability.BorderVNP.PackedLocatedEmitterOperands
import OAI.Computability.BorderVNP.DiagonalSupportedReaderClock
import OAI.Computability.BorderVNP.DiagonalCalendarTaskRoom
import OAI.Computability.BorderVNP.DiagonalIssuedJointCharge

set_option Elab.async true

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/PackedFrozenEnrichedPacketGeometry.lean
section

/-! # The issued signed field representation on the enriched terminal network -/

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
open CellPacketGeometry
open Packing.CellAddresses Packing.CellAddressPhysical Packing.RoutingOutputs
set_option quotPrecheck false
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator ParseBatchSort
open Diagonal DiagonalResidueRAM Branch TeamContraction.ProcessorSlots RoutingISA.Pins GeometryAdvice GeometryFrameEncoding
attribute [local instance] portFintype
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {R time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r time pins link inner n Edge)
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
local_atom "a₀" => Boundary.seedState S G d order position copies table geom
local_atom "old₀" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geom
local_atom "fmt" => Boundary.seedFormat G order position copies
local_atom "source" => plan.frozenStart G order position σ

local_atom "seed₀" => plan.frozenLeaf G order position W tag sites edges ports table x

variable (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < m)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ)

local_atom "compiled" => plan.compiled
local_atom "steps" => (compiled).tapeSteps fmt header key wr hm
local_atom "names" => (compiled).privateSiteRows key seeds


variable {reserve : ℕ} (widths : ℕ → ℕ)
    (ord : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) j ≃ Fin (widths j))
    (fit : broadcastWidth (fan S) widths T ≤ reserve)

local_atom "epochFormat" => ProgramSchemas.epoch S (d+1) w fmt T
local_atom "aug" => compile steps T le_rfl (repeatLeaf (fan S) source T)
local_atom "base" => (plan.execute G order position σ).choose


variable {rTime rPins ell rInner : ℕ} {Wire : Type}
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

/-- The issued field and its actual evaluated operand on this terminal history. -/
noncomputable abbrev frozenIssuedReportGeometry := (F₂,(source₂).eval input₁)

local notation3 (prettyPrint := false) "attachedProgram[" h "]" => sewnPrograms N₀ lane₁ (h).bundle
  (fun _ : FreeBlock R tiles => g₁) (freeLane hg (gridRoom actual Fintype.card_pos)) (h).groupOwner
    ((h).groupAligned hg (gridRoom actual Fintype.card_pos)) (s₁).rows.edge oldPort edge₁ port₁ prior₁

include pw room hook in
/-- The reached signed field names the actual enriched sites, cables, grouped
ports, and private widths. Equality of the two host assignments transports
the already evaluated field; all registers and inputs stay on the same q. -/
theorem frozen_issued_enriched_rep
    (installed : (seed₀).val.pack.layout = (wiredGrid actual axes d order position).groupedRepeat
      (fun _ : Fin tiles => g₁) order copies) :
    let N := enrichedSewnLayout actual axes d order position count (compiled).machine seed₀ installed q
    let ps := enrichedSewnPrograms actual axes d order position count (compiled).machine seed₀ installed oldPort hp₁ q prior₁
    Packing.CellAddressPhysical.Represents N cells₁ (fun v => (ps v).program.size) (s₁).rows.site edge₁ port₁ F₂ ((source₂).eval input₁) := by
  intro N ps
  let attach := h₁
  let retained := enrichedBlockHosts actual axes d order position count (compiled).machine seed₀ installed q
  have same : attach = retained :=
    enrichedBlockHosts_attached actual axes d order position count (compiled).machine seed₀ installed q
  have rep := (plan.frozen_signed_packet_geometry G order position W tag sites edges ports table x wr hm
    seeds number widths ord fit actual count cellNumber vf cf hg short pw extend room hook q).2.1
  change Packing.CellAddressPhysical.Represents (finalLayout p₁ attach) cells₁ (fun v => ((attachedProgram[attach]) v).program.size)
    (s₁).rows.site edge₁ port₁ F₂ ((source₂).eval input₁) at rep
  rw [same] at rep
  exact rep

/-- The emitted cell's private dimension is exactly the original enriched
network's dimension. Both the network and all site program sizes are
transported along the equality of the two host assignments for this history. -/
theorem frozen_enriched_externalBase
    (installed : (seed₀).val.pack.layout = (wiredGrid actual axes d order position).groupedRepeat
      (fun _ : Fin tiles => g₁) order copies) (c : Fin cells) :
    let N := enrichedSewnLayout actual axes d order position count (compiled).machine seed₀ installed q
    let ps := enrichedSewnPrograms actual axes d order position count (compiled).machine seed₀ installed oldPort hp₁ q prior₁
    Packing.CellAddresses.externalBase (finalLayout p₁ h₁) cells₁ c (fun v => ((attachedProgram[h₁]) v).program.size) =
      Packing.CellAddresses.externalBase N cells₁ c (fun v => (ps v).program.size) := by
  intro N ps
  let attach := h₁
  let retained := enrichedBlockHosts actual axes d order position count (compiled).machine seed₀ installed q
  have same : attach=retained :=
    enrichedBlockHosts_attached actual axes d order position count (compiled).machine seed₀ installed q
  change Packing.CellAddresses.externalBase (finalLayout p₁ attach) cells₁ c (fun v => ((attachedProgram[attach]) v).program.size) =
    Packing.CellAddresses.externalBase (finalLayout p₁ retained) cells₁ c (fun v => ((attachedProgram[retained]) v).program.size)
  rw [same]

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenInverseRanks.lean
section

/-! # Complete descriptor inverse ranks and extent on an original frozen history -/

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
local_atom "mass" => initialMass (D:=D) n r d copies headerFactor
local_atom "V" => CoverScale.sites (Cube D) (d+1)
local_atom "extent" => copies*GridHosts.inputBlockWidth r n axes d
local_atom "header" => WorkWords.grouped V extent
local_atom "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local_atom "geom" => (plan.execute G order position σ).choose.eval x
local_atom "a₀" => Boundary.seedState S G d order position copies table geom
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

open private oldWire staged_old from OAI.Computability.BorderVNP.PackedNativeDemandDestination
open private select_id from OAI.Computability.BorderVNP.PackedNativeDemandCableCast

variable (dir : Directory.Layout) (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (cellPos : 0 < cells) (ownerFits : k ≤ packetWidth)
local_atom "H₁" => boundaryShape S (d+1) T
local_atom "J₁" => (fan S)^T*tiles
local_atom "live₁" => (R+1)*tiles
local_atom "actualShape" => (⟨(H₁).sites,(H₁).edges+(p₁).slots⟩ : Shape)
local_atom "publicDir" => {dir with sites := tiles, entries := J₁}
local_atom "boxes₁" => scheduledBoxes publicDir rfl number sitePos
local_atom "old₁" => (originalPins sitePos offs : Fin J₁ → Fin (H₁).sites)
local_atom "roles₁" => (⟨(s₁).rows.site,edge₁⟩ : Rows actualShape finalN)
local_atom "channels" => (groupedGridRows G axes d order position copies).edge
local_atom "groups" => Equiv.toEmbedding (Equiv.refl (Fin tiles))
local_atom "body₁" => fun j : Fin J₁ => W.seedStored position tag sites edges ports channels groups
  (order (finProdFinEquiv.symm j).2)
local_atom "occupied₁" => fun i => oldWire (FinalTies.sewnPresent p₁ FinalTies.routePresent i)
local_atom "keep₁" => Retained.Terminal.saved (X := σ) (reserve := reserve) epochFormat

variable {qbits tagCap control : ℕ} (arena stride gap desc gadgets digits : ℕ)
    (controls : Fin control → Fin (2^packetWidth))
local_atom "final₁" => FinalTies.tieSchema ((H₁).edges+(p₁).slots) live₁ packetWidth
local_atom "priv₁" => FinalReports.Spare.priv (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J₁)
local_atom "reports₁" => FinalReports.Spare.reports (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J₁)
local_atom "signed₁" => SignedFields.liveFrame F₂ boxes₁ old₁ arena stride gap desc gadgets digits
local_atom "feeds₁" => Terminal.feeds (s:=actualShape) F₂ occupied₁ (fun _ => true) boxes₁ hist₁ signed₁ (.inr true)
variable (hs : ∀ j, (((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).tags j).length≤tagCap) (hf : ∀ j, ((FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth).tags j).length≤tagCap)
    (keyFits : 60*logWidth r n≤qbits) (sitesFit : (boundaryShape S (d+1) T).sites<2^qbits)
    (keysFit : cells+1<2^k) (sw : ∀ j, ((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).width j≤packetWidth)
local_atom "tpl₁" => template scp final₁ boxes₁ hs hf priv₁ reports₁
local_atom "ptr₁" => (fun i : Fin J₁ => Sum.inl (Sum.inr i) : Fin J₁ → (tpl₁).Fields)
variable (pad : (roster (boundaryShape S (d+1) T).sites ((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))) (FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth)).length<2^qbits)
    (dest hdr : ℕ)
local_atom "at₁" => Retained.packetBase dest ((H₁).edges+(p₁).slots) cells J₁ live₁ control
local_atom "packet₁" => (feeds₁).ordered scp final₁ boxes₁ hs hf priv₁ reports₁ keyFits keyFits sitesFit
  (Nat.lt_trans (Nat.lt_succ_self cells) keysFit) sw (fun _ => le_rfl) (fun _ => Fin.last cells) ptr₁ pad at₁ hdr
local_atom "out₁" => frozenPacketEmitter (reserve := reserve) S G order position σ actual
  count cellNumber vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits controls
  hs hf keyFits sitesFit keysFit sw pad dest hdr
local_atom "read₁" => Sum.elim ((source₂).eval input₁) saved₁
local_atom "cell₁" => TerminalTable.cell F₂ cellPos ((source₂).eval input₁)
local_atom "bit₁" => TerminalTable.bitStart F₂ ((source₂).eval input₁)
local_atom "box₁" => TerminalTable.boxStart F₂ boxes₁ cellPos ((source₂).eval input₁)
local_atom "args₁" => (feeds₁).arguments read₁
local_atom "directory₁" => directory scp final₁ boxes₁ hs hf priv₁ reports₁
  args₁ ((hist₁).eval read₁) ((feeds₁).binding.eval read₁) cell₁ bit₁ box₁
local_atom "field₁" => fun (i : Fin (roster (H₁).sites scp final₁).length) =>
  scalarArgs (cap := tagCap) scp final₁ ((hist₁).eval read₁) ((feeds₁).binding.eval read₁) bit₁ box₁ ((roster (H₁).sites scp final₁).get i)

/-- The actual signed packet's grouped cell directory on this original
frozen history. It includes the native private, report and placed code fields. -/
noncomputable def frozenIssuedDirectory :
    SiteWords.Directory (Fin (roster (H₁).sites scp final₁).length) (Fin J₁) (cells+1) := directory₁

local notation3 (prettyPrint := false) "attachedProgram[" h "]" => sewnPrograms N₀ lane₁ (h).bundle
  (fun _ : FreeBlock R tiles => g₁) (freeLane hg (gridRoom actual Fintype.card_pos)) (h).groupOwner
    ((h).groupAligned hg (gridRoom actual Fintype.card_pos)) (s₁).rows.edge oldPort edge₁ port₁ prior₁

include pw room hook in
/-- The actual published private width at this ordinal is the width of the
original enriched network, after transporting its complete site programs,
including those of all retained old sites. -/
theorem frozen_enriched_directory_width
    (installed : (seed₀).val.pack.layout=(wiredGrid actual axes d order position).groupedRepeat
      (fun _ : Fin tiles => g₁) order copies)
    (sizeFit : ∀ c, guessedSize finalN cells₁ c+siteSize finalN cells₁ c (fun v => (rawState v).program.size)
      +suppliedSize finalN cells₁ c < 2^packetWidth)
    (c : Fin cells)
    (countRoom : guessedSize finalN cells₁ c+siteSize finalN cells₁ c (fun v => (rawState v).program.size)
      +suppliedSize finalN cells₁ c+gadgets*digits ≤ 2^packetWidth) :
    let N := enrichedSewnLayout actual axes d order position count (compiled).machine seed₀ installed q
    let ps := enrichedSewnPrograms actual axes d order position count (compiled).machine seed₀ installed oldPort hp₁ q prior₁
    (directory₁).privateWires c.castSucc=externalBase N cells₁ c (fun v => (ps v).program.size) := by
  intro N ps
  have emitted := plan.frozen_private_extent G order position W tag sites edges ports table x wr hm seeds number
    widths ord fit actual count cellNumber vf cf hg short pw extend room hook q dir sitePos cellPos arena stride gap
    desc gadgets digits hs hf sizeFit c countRoom
  let attach := h₁
  let retained := enrichedBlockHosts actual axes d order position count (compiled).machine seed₀ installed q
  have same : attach=retained :=
    enrichedBlockHosts_attached actual axes d order position count (compiled).machine seed₀ installed q
  apply emitted.1.trans
  change externalBase (finalLayout p₁ attach) cells₁ c (fun v => ((attachedProgram[attach]) v).program.size) =
    externalBase (finalLayout p₁ retained) cells₁ c (fun v => ((attachedProgram[retained]) v).program.size)
  rw [same]

variable (bankLayout : CellBanks.Layout) (bundleBits : ℕ) (shapes : Fin ((fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d) → BottomReports.BundleSort.Shape)
local_atom "banks" => ({bankLayout with cells := cells} : CellBanks.Layout)
local_atom "bankValid" => VPVNP.VerifierNetwork.Frame.initial (fun _ : Unit => Sum.inr true)
local_atom "bankSource" => BottomReports.BundleSort.source cells bundleBits
  (BottomReports.BundleSort.geometryHeaders F₂ old₁ desc (BottomReports.BundleSort.bankConfig banks gap bankValid) shapes)
local_atom "packetSize" => signedGridOutputCount ((H₁).edges+4*(R+1)*tiles) cells J₁ live₁
  control (Total (tpl₁).publicDepth (tpl₁).chunkDepth)
local_atom "fullSize" => packetSize+(2^bundleBits+2^bundleBits)
local_atom "fullEmit" => frozenPacketWithBundles (reserve := reserve) S G order position σ actual
  count cellNumber vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits controls hs hf
  keyFits sitesFit keysFit sw pad dest hdr bankLayout bundleBits shapes

/-- Every inverse descriptor rank in the complete padded sort is directly
read on this frozen return. Its two banks, including all unused ordinals,
lie in the emitted public output before the signed cube header. -/
theorem frozen_bundle_descriptor_inverse (fixed : control=37) (wide : 2^(tpl₁).chunkDepth≤2^packetWidth)
    {hw guess timeBound : ℕ} {code : Code} {pub : Arg → Word hw} {mac : TeamOpcode.Macros hw 8}
    {bank : RoutingISA.Bank hw} {mem : Memory hw} {ok : Prop} {resident : (Fin guess → Bool) → Memory hw → Prop}
    (wfit : packetWidth≤hw)
    (paths : ProfilePaths code guess pub mac bank mem ok timeBound dest (emittedWords aug (broadcastOrder (fan S) widths ord T)
      fit fullEmit x code₁) resident) (run : Returns code pub mac bank mem) :
    let dirs := frozenPacketDirectories tpl₁ dest ((H₁).edges+(p₁).slots) J₁ live₁ bundleBits
    (∀ i : Fin dirs.padded, readings run.val.2.2 (dirs.sorted+(dirs.padded+i.val))<dirs.padded) ∧
      dirs.sorted=descriptorBank at₁ (tpl₁).publicDepth ∧ dirs.padded=2^(tpl₁).chunkDepth ∧
      dirs.stops=cells+1+(Schema.coords ((directory₁).referenceRows ptr₁).length).length ∧
      dirs.sorted+2*dirs.padded≤dest+fullSize := by
  intro dirs
  have split := ProfilePaths.split_headerBanks aug (broadcastOrder (fan S) widths ord T) fit x code₁ out₁ source₂
    banks F₂ old₁ desc gap shapes bankValid paths
  have output := (plan.frozen_prepared_words G order position W tag sites edges ports table x wr hm number widths ord fit actual
    count cellNumber vf cf hg short extend q dir sitePos ownerFits arena stride gap desc gadgets digits controls hs hf keyFits
    sitesFit keysFit sw pad dest hdr wfit split.1 run).2.2.2
  let lim := descriptorBank at₁ (tpl₁).publicDepth+2^(tpl₁).chunkDepth
  have ranks := (feeds₁).descriptor_room scp final₁ boxes₁ hs hf priv₁ reports₁ keyFits keyFits sitesFit
    (Nat.lt_trans (Nat.lt_succ_self cells) keysFit) sw (fun _ => le_rfl) (fun _ => Fin.last cells) ptr₁ pad at₁ hdr
    read₁ (readings run.val.2.2) wide lim le_rfl output
  have loc := frozenPacketDirectories_locations tpl₁ dest ((H₁).edges+(p₁).slots) J₁ live₁ bundleBits
  have baseEq : at₁=Retained.packetBase dest ((H₁).edges+(p₁).slots) cells J₁ live₁ 37 :=
    congrArg (Retained.packetBase dest ((H₁).edges+(p₁).slots) cells J₁ live₁) fixed
  have sortBase : dirs.sorted=descriptorBank at₁ (tpl₁).publicDepth := baseEq ▸ loc.1
  have refs := directory_reference_count scp final₁ boxes₁ hs hf priv₁ reports₁ args₁ ((hist₁).eval read₁)
    ((feeds₁).binding.eval read₁) cell₁ bit₁ box₁ ptr₁
  refine ⟨?_,sortBase,loc.2.1,?_,?_⟩
  · intro i
    rw [sortBase]
    exact (ranks i).1
  · rw [refs,Schema.coords_length]
    exact loc.2.2.1
  · have payload : dirs.bundlePayload=dest+packetSize :=
      loc.2.2.2.1.trans (congrArg (fun c : ℕ => dest+signedGridOutputCount ((H₁).edges+(p₁).slots)
        cells J₁ live₁ c (Total (tpl₁).publicDepth (tpl₁).chunkDepth)) fixed.symm)
    have endOfSort : dirs.sorted+2*dirs.padded=dirs.bundlePayload := by
      change descriptorBank (Retained.packetBase dest ((H₁).edges+(p₁).slots) cells J₁ live₁ 37) (tpl₁).publicDepth +
        2*2^(tpl₁).chunkDepth = controlsBase dest ((H₁).edges+(p₁).slots) cells J₁ live₁+37+Total (tpl₁).publicDepth (tpl₁).chunkDepth
      simp only [descriptorBank,Retained.packetBase,Total]
      omega
    rw [endOfSort,payload]
    exact Nat.add_le_add_left (Nat.le_add_right packetSize _) dest

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenIssuedCellDirectory.lean
section

/-! # The reported private program on each genuine sparse cell -/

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
local_atom "mass" => initialMass (D:=D) n r d copies headerFactor
local_atom "V" => CoverScale.sites (Cube D) (d+1)
local_atom "extent" => copies*GridHosts.inputBlockWidth r n axes d
local_atom "header" => WorkWords.grouped V extent
local_atom "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local_atom "geom" => (plan.execute G order position σ).choose.eval x
local_atom "a₀" => Boundary.seedState S G d order position copies table geom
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

open private oldWire staged_old from OAI.Computability.BorderVNP.PackedNativeDemandDestination
open private select_id from OAI.Computability.BorderVNP.PackedNativeDemandCableCast

variable (dir : Directory.Layout) (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (cellPos : 0 < cells) (ownerFits : k ≤ packetWidth)
local_atom "H₁" => boundaryShape S (d+1) T
local_atom "J₁" => (fan S)^T*tiles
local_atom "live₁" => (R+1)*tiles
local_atom "actualShape" => (⟨(H₁).sites,(H₁).edges+(p₁).slots⟩ : Shape)
local_atom "publicDir" => {dir with sites := tiles, entries := J₁}
local_atom "boxes₁" => scheduledBoxes publicDir rfl number sitePos
local_atom "old₁" => (originalPins sitePos offs : Fin J₁ → Fin (H₁).sites)
local_atom "roles₁" => (⟨(s₁).rows.site,edge₁⟩ : Rows actualShape finalN)
local_atom "channels" => (groupedGridRows G axes d order position copies).edge
local_atom "groups" => Equiv.toEmbedding (Equiv.refl (Fin tiles))
local_atom "body₁" => fun j : Fin J₁ => W.seedStored position tag sites edges ports channels groups
  (order (finProdFinEquiv.symm j).2)
local_atom "occupied₁" => fun i => oldWire (FinalTies.sewnPresent p₁ FinalTies.routePresent i)
local_atom "keep₁" => Retained.Terminal.saved (X := σ) (reserve := reserve) epochFormat

variable {qbits tagCap control : ℕ} (arena stride gap desc gadgets digits : ℕ)
    (controls : Fin control → Fin (2^packetWidth))
local_atom "final₁" => FinalTies.tieSchema ((H₁).edges+(p₁).slots) live₁ packetWidth
local_atom "priv₁" => FinalReports.Spare.priv (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J₁)
local_atom "reports₁" => FinalReports.Spare.reports (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J₁)
local_atom "signed₁" => SignedFields.liveFrame F₂ boxes₁ old₁ arena stride gap desc gadgets digits
local_atom "feeds₁" => Terminal.feeds (s:=actualShape) F₂ occupied₁ (fun _ => true) boxes₁ hist₁ signed₁ (.inr true)
variable (hs : ∀ j, (((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).tags j).length≤tagCap) (hf : ∀ j, ((FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth).tags j).length≤tagCap)
    (keyFits : 60*logWidth r n≤qbits) (sitesFit : (boundaryShape S (d+1) T).sites<2^qbits)
    (keysFit : cells+1<2^k) (sw : ∀ j, ((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).width j≤packetWidth)
local_atom "tpl₁" => template scp final₁ boxes₁ hs hf priv₁ reports₁
local_atom "ptr₁" => (fun i : Fin J₁ => Sum.inl (Sum.inr i) : Fin J₁ → (tpl₁).Fields)
variable (pad : (roster (boundaryShape S (d+1) T).sites ((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))) (FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth)).length<2^qbits)
    (dest hdr : ℕ)
local_atom "at₁" => Retained.packetBase dest ((H₁).edges+(p₁).slots) cells J₁ live₁ control
local_atom "packet₁" => (feeds₁).ordered scp final₁ boxes₁ hs hf priv₁ reports₁ keyFits keyFits sitesFit
  (Nat.lt_trans (Nat.lt_succ_self cells) keysFit) sw (fun _ => le_rfl) (fun _ => Fin.last cells) ptr₁ pad at₁ hdr
local_atom "out₁" => frozenPacketEmitter (reserve := reserve) S G order position σ actual
  count cellNumber vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits controls
  hs hf keyFits sitesFit keysFit sw pad dest hdr
local_atom "read₁" => Sum.elim ((source₂).eval input₁) saved₁
local_atom "cell₁" => TerminalTable.cell F₂ cellPos ((source₂).eval input₁)
local_atom "bit₁" => TerminalTable.bitStart F₂ ((source₂).eval input₁)
local_atom "box₁" => TerminalTable.boxStart F₂ boxes₁ cellPos ((source₂).eval input₁)
local_atom "args₁" => (feeds₁).arguments read₁
local_atom "directory₁" => directory scp final₁ boxes₁ hs hf priv₁ reports₁
  args₁ ((hist₁).eval read₁) ((feeds₁).binding.eval read₁) cell₁ bit₁ box₁
local_atom "field₁" => fun (i : Fin (roster (H₁).sites scp final₁).length) =>
  scalarArgs (cap := tagCap) scp final₁ ((hist₁).eval read₁) ((feeds₁).binding.eval read₁) bit₁ box₁ ((roster (H₁).sites scp final₁).get i)

local notation3 (prettyPrint := false) "attachedProgram[" h "]" => sewnPrograms N₀ lane₁ (h).bundle
  (fun _ : FreeBlock R tiles => g₁) (freeLane hg (gridRoom actual Fintype.card_pos)) (h).groupOwner
    ((h).groupAligned hg (gridRoom actual Fintype.card_pos)) (s₁).rows.edge oldPort edge₁ port₁ prior₁


local_atom "liveOwner" => fun i =>
  ((Function.partialInv (s₁).rows.site i).map (fun v => (cells₁ v).val)).getD 0

include pw room hook in
/-- The returned sparse cell contains the count digits and records of its
actual original programs. The padded owner is read only at occupied site
names, where the emitted decoder recovers the true cell ordinal. -/
theorem frozen_enriched_cell_directory
    (installed : (seed₀).val.pack.layout=(wiredGrid actual axes d order position).groupedRepeat
      (fun _ : Fin tiles => g₁) order copies)
    {controlWords : Fin control → ℕ} {ram : ℕ → ℕ}
    (marked : plan.FrozenPreparedImage G order position W tag sites edges ports table x wr hm seeds number
      widths ord fit actual count cellNumber vf cf hg short extend q dir sitePos cellPos arena stride gap desc gadgets digits
      hs hf dest hdr controlWords ram)
    (c : Fin cells) :
    let N := enrichedSewnLayout actual axes d order position count (compiled).machine seed₀ installed q
    let ps := enrichedSewnPrograms actual axes d order position count (compiled).machine seed₀ installed oldPort hp₁ q prior₁
    let state := fun v => (ps v).program
    ((directory₁).privateWires c.castSucc = FinalCell.privateBits N (fun v => (cells₁ v).val) state c.val ∧
     (directory₁).reports c.castSucc = DiagonalTallyCellReports.countFields
       (FinalCell.countBase N (fun v => (cells₁ v).val) state c.val) gadgets digits) ∧
    ∀ slot pb db eb scratch burst bytes,
      ((directory₁).placed c.castSucc hdr slot body₁ pb db eb scratch burst bytes).directory =
        FinalCell.directory liveOwner N (fun v => (cells₁ v).val) (s₁).rows.site edge₁ port₁
          state c.val ((directory₁).reports c.castSucc) := by
  intro N ps state
  obtain ⟨⟨priv,reports⟩,placed⟩ := marked.2.2.2 c
  let attach := h₁
  let retained := enrichedBlockHosts actual axes d order position count (compiled).machine seed₀ installed q
  have same : attach=retained :=
    enrichedBlockHosts_attached actual axes d order position count (compiled).machine seed₀ installed q
  let cellsNat := fun v => (cells₁ v).val
  have physical := (plan.frozen_signed_packet_geometry G order position W tag sites edges ports table x wr hm
    seeds number widths ord fit actual count cellNumber vf cf hg short pw extend room hook q).2.1
  have agree (v : (finalN).Site) : (cell₁ ((s₁).rows.site v)).val=liveOwner ((s₁).rows.site v) := by
    have named := congrArg (fun o : Option (finalN).Site => (o.map (fun u => (cells₁ u).val)).getD 0)
      (Function.partialInv_left (s₁).rows.site.injective v)
    exact (congrArg Fin.val (TerminalTable.cell_live F₂ finalN cells₁ (s₁).rows.site edge₁ port₁
      (fun u => (rawState u).program) cellPos physical v)).trans named.symm
  refine ⟨⟨priv.trans ?_,reports.trans ?_⟩,?_⟩
  · exact congrArg (fun h => FinalCell.privateBits (finalLayout p₁ h) cellsNat
      (fun v => ((attachedProgram[h]) v).program) c.val) same
  · exact congrArg (fun h => DiagonalTallyCellReports.countFields (FinalCell.countBase (finalLayout p₁ h) cellsNat
      (fun v => ((attachedProgram[h]) v).program) c.val) gadgets digits) same
  · intro slot pb db eb scratch burst bytes
    apply (placed slot pb db eb scratch burst bytes).trans
    refine (FinalCell.directory_congr_occupied finalN cellsNat (s₁).rows.site edge₁ port₁
      (fun v => (rawState v).program) (fun i => (cell₁ i).val) liveOwner agree c.val _).trans ?_
    exact congrArg (fun h => FinalCell.directory liveOwner (finalLayout p₁ h) cellsNat
      (s₁).rows.site edge₁ port₁ (fun v => ((attachedProgram[h]) v).program) c.val
      ((directory₁).reports c.castSucc)) same

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarIssuedReportGeometry.lean
section

/-! # The exact issued report geometry on the selected native calendar -/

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
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 7000
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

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
local_atom "task₁" => b.frozenSignedTask cube (l+1) l (size₁) header (initial₁)
  (dir₁) cap₁ ceiling₁ (located₁).outputs (w₁) (located₁).directories

open Packing.Inherited Packing.Inherited.FrozenTape CellPacketGeometry CellPacketGeometry.History
open CellPacketGeometry.LiveWords CellSparse.Packet TerminalCells
open Diagonal.CellEntries ParseBatchSort
local_atom "short₁" => 60*logWidth (r₁) (l+1)
local_atom "cells₁" => CoverScale.sites (Cube D) (EnrichedOuter.depth S (d₁+1) T₁)
local_atom "live₁" => (R₁+1)*tiles
local_atom "hooks₁" => Fintype.card (paid.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
local_atom "num₁" => fun z : paid.Entry => cube.scalarNumber paid (.inl z)

/-- The actual exported field and its evaluated input on each selected calendar history. -/
noncomputable abbrev SignedCalendarAt.frozenReportGeometry
    (values : (seedBundle tape₁ axes (d₁) order₁ position copies₁).Tables F) :=
  let plan := cal.seed.choose
  let wr := cal.seed.choose_spec.choose
  let witness := cal.frozenWitness
  let named := witness.routedFine position
  let sites := (Fintype.equivFin named.Site).toEmbedding
  let edges := (Fintype.equivFin named.Edge).toEmbedding
  let ports := (Fintype.equivFin (Fin (r₁) × Fin (publicWidth tape₁))).toEmbedding
  let tag := ParseTable.signedLiteralCode (s:=size₁) ord
  let x := fun _ : Unit => false
  let before := plan.frozenLeaf tape₁ order₁ position witness tag sites edges ports values x
  let hw := (withStartup (signedBody (cube.cubeID paid))).program
  let data := cal.frozenSites grid qpos position chart reader chargeFit
  let actual := wiringWith prog₁ hw data (pins₁) (ℓ₁) (l+1) (ec₁) (geo₁).fits
  let inputs := cal.frozenPacketInputs grid position
  let shape := inputs grid.sites_pos
  let small := shape.2.1
  let owners := Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
  let widths := fun i => Fintype.card (Machine.Guess S (d₁+1) (fun _ _ => short₁) i)
  let slots := fun i => Fintype.equivFin (Machine.Guess S (d₁+1) (fun _ _ => short₁) i)
  fun hist : (packHistory before plan.compiled.machine.epoch T₁).Index =>
    plan.frozenIssuedReportGeometry tape₁ order₁ position witness tag sites edges ports values x wr hm
      widths slots (plan.profile_order_fits widths slots) actual owners small.2.2.2.2.2
      (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self cells₁) small.2.2.2.2.1)) small.2.2.2.1 hist

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarWriterTopology.lean
section

/-! # Network representation and wire-size bounds for a returned signed history -/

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
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 7000
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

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
local_atom "task₁" => b.frozenSignedTask cube (l+1) l (size₁) header (initial₁)
  (dir₁) cap₁ ceiling₁ (located₁).outputs (w₁) (located₁).directories

open Packing.Inherited Packing.Inherited.FrozenTape CellPacketGeometry CellPacketGeometry.History
open CellPacketGeometry.LiveWords CellSparse.Packet TerminalCells
open Diagonal.CellEntries ParseBatchSort
local_atom "short₁" => 60*logWidth (r₁) (l+1)
local_atom "cells₁" => CoverScale.sites (Cube D) (EnrichedOuter.depth S (d₁+1) T₁)
local_atom "live₁" => (R₁+1)*tiles
local_atom "hooks₁" => Fintype.card (paid.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
local_atom "num₁" => fun z : paid.Entry => cube.scalarNumber paid (.inl z)

/-- The word-by-word representation and the per-cell wire-size bounds for
the candidate writer on this selected history, using the actual enriched
free bits installed at each physical site. -/
noncomputable def SignedCalendarAt.frozenWriterTopology
    (values : (seedBundle tape₁ axes (d₁) order₁ position copies₁).Tables F) :=
  let plan := cal.seed.choose
  let wr := cal.seed.choose_spec.choose
  let fit := cal.seed.choose_spec.choose_spec
  let witness := cal.frozenWitness
  let named := witness.routedFine position
  let sites := (Fintype.equivFin named.Site).toEmbedding
  let edges := (Fintype.equivFin named.Edge).toEmbedding
  let ports := (Fintype.equivFin (Fin (r₁) × Fin (publicWidth tape₁))).toEmbedding
  let tag := ParseTable.signedLiteralCode (s:=size₁) ord
  let x := fun _ : Unit => false
  let before := plan.frozenLeaf tape₁ order₁ position witness tag sites edges ports values x
  let hw := (withStartup (signedBody (cube.cubeID paid))).program
  let data := cal.frozenSites grid qpos position chart reader chargeFit
  let actual := wiringWith prog₁ hw data (pins₁) (ℓ₁) (l+1) (ec₁) (geo₁).fits
  let inputs := cal.frozenPacketInputs grid position
  let shape := inputs grid.sites_pos
  let small := shape.2.1
  let owners := Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
  let widths := fun i => Fintype.card (Machine.Guess S (d₁+1) (fun _ _ => short₁) i)
  let slots := fun i => Fintype.equivFin (Machine.Guess S (d₁+1) (fun _ _ => short₁) i)
  let sourceBounds := grid.source_bounds
  let installed := (plan.frozen_leaf_installed tape₁ order₁ position witness tag sites edges ports values x).trans
    (SewnTape.native_grid_installed order₁ position prog₁ hw data (geo₁).fits)
  let key := Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d₁))
  let oldPorts := Flat.portRows T₁ (privatePorts S key T₁)
  let valid : (fieldSewParams actual axes d₁).Valid :=
    ⟨grid.block_pos,grid.block_le.trans_eq grid.link_eq,GridHosts.gridRoom actual Fintype.card_pos⟩
  let charged := 15*(S.publicProgramFactor^T₁*initialMass (D:=D) (l+1) r₁ d₁ copies₁ header)
  let fits : charged < 2^w₁ := sourceBounds.2.trans_le (Nat.pow_le_pow_right (by decide : 0<2) small.2.2.2.1)
  fun hist : (packHistory before plan.compiled.machine.epoch T₁).Index =>
    let stack := (plan.frozen_signed_packet_fields tape₁ order₁ position witness tag sites edges ports values x
      (fun t i z => (RowTrace.seedNumber S (d₁+1) t i z).val) num₁ oldPorts actual grid.count valid owners hm installed
      hist dir₁ grid.sites_pos).1
    PLift.up <| And.intro
      (plan.frozen_issued_enriched_rep tape₁ order₁ position witness tag sites edges ports values x wr hm
      (fun h i z => (RowTrace.seedNumber S (d₁+1) h i z).val) num₁ widths slots (plan.profile_order_fits widths slots)
      actual grid.count owners small.2.2.2.2.2 (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self cells₁) small.2.2.2.2.1))
      grid.block_pos (grid.block_le.trans_eq grid.link_eq) sourceBounds.1 small.2.2.2.1 sourceBounds.2 fit.2.2.2.1
      hist installed)
      (fun c => (stack c).trans_lt fits)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarReturnedMarkers.lean
section

/-! # The actual marked cell directory on a selected calendar return -/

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
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 7000
set_option maxHeartbeats 1900000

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


open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round Cover
open EnrichedOuter

attribute [local instance] portFintype
local_atom "plan₁" => cal.seed.choose
local_atom "wr₁" => cal.seed.choose_spec.choose
local_atom "inputs₁" => grid.packet_inputs φ q adv c charge factor coeff cal.output
  (tape₁) (grid.template_directory (pins₁) (geo₁)).1 grid.link_eq.symm (order₁) position description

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
local_atom "task₁" => b.frozenSignedTask cube (l+1) l (size₁) header (initial₁)
  (dir₁) cap₁ ceiling₁ (located₁).outputs (w₁) (located₁).directories


local_atom "physical₁" => cal.frozenSites grid qpos position chart reader chargeFit
local_atom "program₁" => (withStartup (signedBody (cube.cubeID paid))).program
local_atom "wired₁" => wiringWith (prog₁) (program₁) physical₁ (pins₁) (ℓ₁) (l+1) ec₁ (geo₁).fits
local notation3 (prettyPrint := false) "emission₁" late => cal.locatedEmitter grid position (initial₁) late
local_atom "names₁" => (cal.frozenWitness).routedFine position
local_atom "sites₁" => (Fintype.equivFin (names₁).Site).toEmbedding
local_atom "edges₁" => (Fintype.equivFin (names₁).Edge).toEmbedding
local_atom "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local_atom "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local_atom "x₁" => fun _ : Unit => false
local_atom "base₁" => (plan₁).frozenStart (tape₁) (order₁) position Unit
local_atom "widths₁" => fun i => Fintype.card (Machine.Guess S (d₁+1)
  (fun _ _ => 60*logWidth (r₁) (l+1)) i)
local_atom "slots₁" => fun i => Fintype.equivFin (Machine.Guess S (d₁+1)
  (fun _ _ => 60*logWidth (r₁) (l+1)) i)
local_atom "head₁" => WorkWords.grouped (CoverScale.sites (Cube D) (d₁+1))
  (copies₁*GridHosts.inputBlockWidth (r₁) (l+1) axes d₁)
local_atom "key₁" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d₁))
local_atom "fmt₁" => Boundary.seedFormat (tape₁) (order₁) position copies₁
local_atom "steps₁" => (plan₁).compiled.tapeSteps (fmt₁) (head₁) (key₁) wr₁ hm
local_atom "hist₁" => compile steps₁ T₁ le_rfl (repeatLeaf (fan S) base₁ T₁)
local_atom "cells₁" => CoverScale.sites (Cube D) (EnrichedOuter.depth S (d₁+1) T₁)
local_atom "fit₁" => (plan₁).profile_order_fits widths₁ slots₁
local_atom "readOrder" => broadcastOrder (fan S) widths₁ slots₁ T₁
local notation3 (prettyPrint := false) "seed₁" v => (plan₁).frozenLeaf (tape₁) (order₁) position cal.frozenWitness tag₁
  sites₁ edges₁ ports₁ v x₁
local_atom "geoSeed" => ((plan₁).execute (tape₁) (order₁) position Unit).choose
local notation3 (prettyPrint := false) "code₁" v => (plan₁).compiled.machine.nativeCode (seed₁ v) geoSeed x₁ rfl widths₁ slots₁ fit₁

local_atom "num₁" => (fun z : paid.Entry => cube.scalarNumber paid (.inl z))

open Packing.RoutingOutputs BottomReports CellPacketGeometry TerminalCells

set_option maxHeartbeats 20000000 in
/-- On each reached site the inverse sort words of the actual installed table
give the true cell marker bounds of this same calendar. A header-only exterior
and any later routing of that header have exactly this property. -/
theorem SignedCalendarAt.frozenSites_marker_read
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (history : (packHistory (seed₁ values) (plan₁).compiled.machine.epoch T₁).Index)
    {guess clock : ℕ} {body : Code} {pub : Arg → Word w₁} {macros : TeamOpcode.Macros w₁ 8}
    {reg : RoutingISA.Bank w₁} {mem : Memory w₁} {ok : Prop} {resident : (Fin guess → Bool) → Memory w₁ → Prop}
    (paths : ProfilePaths body guess pub macros reg mem ok clock
      (Allocation.dest ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁)
      (nativeTableWords ((located₁).raw.reserve ceiling₁) (((code₁ values) history).val)) resident)
    (run : Returns body pub macros reg mem) :
    (located₁).directories.MarkerBounds (Fintype.card (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))) (readings run.val.2.2) := by
  classical
  let actual := wired₁
  let chosen := located₁
  let emitter := (emission₁ actual)
  let shape := (cal.frozenPacketInputs grid position) grid.sites_pos
  let size := shape.2.1
  let tags := cal.frozenPacketTags grid position
  let owners := Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
  let fresh := (initial₁).next+7*(dir₁).candidates
  let dest := Allocation.dest fresh cap₁ ceiling₁ chosen.outputs w₁
  let ctrl : Fin 37 → Fin (2^w₁) := fun i => Fin.ofNat _ (emitter.task.controls i.val)
  let banks := emitter.task.cube.cellWriter (initial₁).frame
    (controlsBase dest ((boundaryShape S (d₁+1) T₁).edges+4*(R₁+1)*tiles)
      (Fintype.card (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))) J₁ ((R₁+1)*tiles)) 0
  have sizeFit := size.2.2.2.2.2
  have room := size.2.2.2.2.1
  have extend := size.2.2.2.1
  have inputs := cal.frozenPacketInputs grid position grid.sites_pos
  dsimp only at inputs
  rw [←Nat.mul_assoc 6 (R₁+1) tiles,←Nat.mul_assoc 4 (R₁+1) tiles] at inputs
  have dims := inputs.2.2.2.2.choose_spec.choose_spec
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,wide,_⟩ :=
    (cal.frozenPacketOperandsFor grid qpos position chart reader chargeFit values history).down
  have late := cal.frozenSites_table grid qpos position chart reader chargeFit
  have native := (reserved_semantics hist₁ readOrder fit₁ emitter.emitter x₁ ceiling₁ (((code₁ values) history).val)).2
  have exactWords : nativeTableWords (chosen.raw.reserve ceiling₁) (((code₁ values) history).val)=
      emittedWords hist₁ readOrder fit₁ emitter.emitter x₁ (((code₁ values) history).val) := by
    change nativeTableWords ((located₁).raw.reserve ceiling₁) _=_
    rw [late.2.2.2]
    exact native
  rw [exactWords] at paths
  have image := (plan₁).frozen_bundle_directory_return tape₁ order₁ position cal.frozenWitness tag₁ sites₁ edges₁ ports₁
    values x₁ wr₁ hm num₁ widths₁ slots₁ fit₁ actual grid.count owners sizeFit
    (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self _) room)) grid.block_pos (grid.block_le.trans_eq grid.link_eq) extend
    history dir₁ grid.sites_pos Fintype.card_pos extend emitter.task.cube.cellBank emitter.task.cube.cellStride
    emitter.task.p.privateGap description (Fintype.card (paid.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width))
    w₁ ctrl tags.1 tags.2 extend dims.1 room inputs.2.2.1 dims.2.2.1 dest (header*logWidth r₁ (l+1)) banks
    (BundleSort.markedDepth (Fintype.card (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))) J₁)
    (cal.frozenWitness.frozenBundleShapes position ((fan S)^T₁) copies₁) rfl wide le_rfl paths run
  exact image.1

local_atom "hooks₁" => Fintype.card (paid.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
local_atom "fresh₁" => (initial₁).next+7*(dir₁).candidates
local_atom "dest₁" => Allocation.dest fresh₁ cap₁ ceiling₁ (located₁).outputs w₁
local_atom "short₁" => 60*logWidth (r₁) (l+1)
local_atom "live₁" => (R₁+1)*tiles
local_atom "shape₁" => boundaryShape S (d₁+1) T₁
local_atom "cables₁" => (shape₁).edges+4*(R₁+1)*tiles
local_atom "sources₁" => (ProgramSchemas.epoch S (d₁+1) short₁ fmt₁ T₁).schema.append
  (Sewn.schema (2*(shape₁).edges+6*(R₁+1)*tiles) short₁)
local_atom "last₁" => FinalTies.tieSchema cables₁ live₁ w₁
local_atom "tpl₁" =>
  CellPacketGeometry.History.template sources₁ last₁ (scheduledBoxes dir₁ rfl num₁ grid.sites_pos)
    (cal.frozenPacketTags grid position).1 (cal.frozenPacketTags grid position).2
    (FinalReports.Spare.priv (C:=cells₁) (g:=hooks₁) (digits:=w₁) (E:=Fin J₁))
    (FinalReports.Spare.reports (C:=cells₁) (g:=hooks₁) (digits:=w₁) (E:=Fin J₁))

local_atom "controlBase₁" => controlsBase dest₁ cables₁ cells₁ J₁ live₁
local_atom "sortedBase₁" => descriptorBank (controlBase₁+37) (tpl₁).publicDepth

/-- The grouped, genuine finite-cell directory of this original packed
public history on the installed verifier. Its entries include the spare cell. -/
noncomputable def SignedCalendarAt.frozenIssuedDirectory
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (history : (packHistory (seed₁ values) (plan₁).compiled.machine.epoch T₁).Index) :
    SiteWords.Directory (Fin (CellPacketGeometry.History.roster (shape₁).sites sources₁ last₁).length)
      (Fin J₁) (cells₁+1) :=
  let size := (cal.frozenPacketInputs grid position grid.sites_pos).2.1
  let tags := cal.frozenPacketTags grid position
  let owners := Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
  let physicalTask := (emission₁ wired₁).task
  (plan₁).frozenIssuedDirectory tape₁ order₁ position cal.frozenWitness tag₁ sites₁ edges₁ ports₁ values x₁
    wr₁ hm num₁ widths₁ slots₁ fit₁ wired₁ grid.count owners size.2.2.2.2.2
    (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self cells₁) size.2.2.2.2.1)) grid.block_pos
    (grid.block_le.trans_eq grid.link_eq) size.2.2.2.1 history dir₁ grid.sites_pos Fintype.card_pos
    physicalTask.cube.cellBank physicalTask.cube.cellStride physicalTask.p.privateGap description hooks₁ w₁ tags.1 tags.2

/-- Every opaque pointer map of the installed cell template has its true
per-history reference count. The sorted stop bank uses exactly this count. -/
theorem SignedCalendarAt.frozenIssuedDirectory_stops
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (history : (packHistory (seed₁ values) (plan₁).compiled.machine.epoch T₁).Index)
    (ptr : Fin J₁ → (tpl₁).Fields) (team frame offsets live ports : ℕ) :
    let dir := cal.frozenIssuedDirectory grid qpos position chart reader chargeFit values history
    let rows := (task₁).controlRows team frame offsets controlBase₁ live ports
    rows.stops=cells₁+1+(Schema.coords (dir.referenceRows ptr).length).length := by
  intro dir rows
  have refs : (dir.referenceRows ptr).length=(tpl₁).chunkLabels.length := by
    apply CellPacketGeometry.History.directory_reference_count
  rw [refs,Schema.coords_length]
  rfl

/-- The native sparse task's descriptor operands, its protected allocation and
all padded inverse entries on the concrete calendar output. -/
def SignedCalendarAt.frozenInverseWindow (ram : ℕ → ℕ) : Prop :=
  ∀ team frame offsets live ports,
    let rows := (task₁).controlRows team frame offsets controlBase₁ live ports
    rows.sorted=sortedBase₁ ∧ rows.padded=2^(tpl₁).chunkDepth ∧
      rows.stops=cells₁+1+(Schema.coords (tpl₁).chunkLabels.length).length ∧
      rows.sorted+2*rows.padded≤(task₁).cube.header.header ∧
      ∀ j : Fin rows.padded, ram (rows.sorted+(rows.padded+j.val))<rows.padded

set_option maxHeartbeats 20000000 in
/-- The complete inverse sort and its end bound are read on the attained
calendar return. The original report task determines the row operands. -/
theorem SignedCalendarAt.frozenSites_inverse_window
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (history : (packHistory (seed₁ values) (plan₁).compiled.machine.epoch T₁).Index)
    {guess clock : ℕ} {body : Code} {pub : Arg → Word w₁} {macros : TeamOpcode.Macros w₁ 8}
    {reg : RoutingISA.Bank w₁} {mem : Memory w₁} {ok : Prop} {resident : (Fin guess → Bool) → Memory w₁ → Prop}
    (paths : ProfilePaths body guess pub macros reg mem ok clock
      (Allocation.dest ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁)
      (nativeTableWords ((located₁).raw.reserve ceiling₁) (((code₁ values) history).val)) resident)
    (run : Returns body pub macros reg mem) :
    cal.frozenInverseWindow grid qpos position chart reader chargeFit (readings run.val.2.2) := by
  classical
  let actual := wired₁
  let chosen := located₁
  let emitter := (emission₁ actual)
  let shape := (cal.frozenPacketInputs grid position) grid.sites_pos
  let size := shape.2.1
  let tags := cal.frozenPacketTags grid position
  let owners := Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
  let fresh := (initial₁).next+7*(dir₁).candidates
  let dest := Allocation.dest fresh cap₁ ceiling₁ chosen.outputs w₁
  let ctrl : Fin 37 → Fin (2^w₁) := fun i => Fin.ofNat _ (emitter.task.controls i.val)
  let banks := emitter.task.cube.cellWriter (initial₁).frame
    (controlsBase dest ((boundaryShape S (d₁+1) T₁).edges+4*(R₁+1)*tiles)
      (Fintype.card (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))) J₁ ((R₁+1)*tiles)) 0
  have sizeFit := size.2.2.2.2.2
  have room := size.2.2.2.2.1
  have extend := size.2.2.2.1
  have inputs := cal.frozenPacketInputs grid position grid.sites_pos
  dsimp only at inputs
  rw [←Nat.mul_assoc 6 (R₁+1) tiles,←Nat.mul_assoc 4 (R₁+1) tiles] at inputs
  have dims := inputs.2.2.2.2.choose_spec.choose_spec
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,wide,_⟩ :=
    (cal.frozenPacketOperandsFor grid qpos position chart reader chargeFit values history).down
  have late := cal.frozenSites_table grid qpos position chart reader chargeFit
  have native := (reserved_semantics hist₁ readOrder fit₁ emitter.emitter x₁ ceiling₁ (((code₁ values) history).val)).2
  have exactWords : nativeTableWords (chosen.raw.reserve ceiling₁) (((code₁ values) history).val)=
      emittedWords hist₁ readOrder fit₁ emitter.emitter x₁ (((code₁ values) history).val) := by
    change nativeTableWords ((located₁).raw.reserve ceiling₁) _=_
    rw [late.2.2.2]
    exact native
  rw [exactWords] at paths
  have image := (plan₁).frozen_bundle_descriptor_inverse tape₁ order₁ position cal.frozenWitness tag₁ sites₁ edges₁ ports₁
    values x₁ wr₁ hm num₁ widths₁ slots₁ fit₁ actual grid.count owners sizeFit
    (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self _) room)) grid.block_pos (grid.block_le.trans_eq grid.link_eq) extend
    history dir₁ grid.sites_pos Fintype.card_pos extend emitter.task.cube.cellBank emitter.task.cube.cellStride
    emitter.task.p.privateGap description (Fintype.card (paid.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width))
    w₁ ctrl tags.1 tags.2 extend dims.1 room inputs.2.2.1 dims.2.2.1 dest (header*logWidth r₁ (l+1)) banks
    (BundleSort.markedDepth (Fintype.card (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))) J₁)
    (cal.frozenWitness.frozenBundleShapes position ((fan S)^T₁) copies₁) rfl wide le_rfl paths run
  intro team frame offsets live ports rows
  have startEq : (located₁).directories.sorted=sortedBase₁ := image.2.1
  have padEq : (located₁).directories.padded=2^(tpl₁).chunkDepth := image.2.2.1
  have stopsEq : (located₁).directories.stops=cells₁+1+(Schema.coords (tpl₁).chunkLabels.length).length := by
    rw [Schema.coords_length]
    rfl
  have protectedEnd : dest+(located₁).outputs≤(task₁).cube.header.header := by
    change dest+(located₁).outputs≤dest+(located₁).outputs+_+_
    omega
  exact ⟨startEq,padEq,stopsEq,image.2.2.2.2.trans protectedEnd,image.1⟩

/-- The selected frozen public packet, all numerical marker bounds, and
the strict order on the two operands read by its true native task. -/
def SignedCalendarAt.frozenIssuedMarkers
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (history : (packHistory (seed₁ values) (plan₁).compiled.machine.epoch T₁).Index) (ram : ℕ → ℕ) : Prop :=
  cal.frozenPacketImage grid qpos position chart reader chargeFit values history ram ∧
  cal.frozenInverseWindow grid qpos position chart reader chargeFit ram ∧
  ∀ team frame offsets live ports,
    let rows := (task₁).controlRows team frame offsets controlBase₁ live ports
    DescriptorRanks (cells₁+1) rows.stops (Nat.clog 2 rows.padded) rows.sorted ram

/-- All descriptor operands required by issuance, read on this one
geometry return of the chosen public history. -/
theorem SignedCalendarAt.frozenSites_issued_marker_output
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (history : (packHistory (seed₁ values) (plan₁).compiled.machine.epoch T₁).Index)
    {guess clock : ℕ} {body : Code} {pub : Arg → Word w₁} {macros : TeamOpcode.Macros w₁ 8}
    {reg : RoutingISA.Bank w₁} {mem : Memory w₁} {ok : Prop} {resident : (Fin guess → Bool) → Memory w₁ → Prop}
    (paths : ProfilePaths body guess pub macros reg mem ok clock
      (Allocation.dest ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁)
      (nativeTableWords ((located₁).raw.reserve ceiling₁) (((code₁ values) history).val)) resident)
    (run : Returns body pub macros reg mem) :
    cal.frozenIssuedMarkers grid qpos position chart reader chargeFit values history (readings run.val.2.2) := by
  obtain ⟨image,ranks⟩ := cal.frozenSites_prepared_output grid qpos position chart reader chargeFit values history paths run
  have window := cal.frozenSites_inverse_window grid qpos position chart reader chargeFit values history paths run
  refine ⟨image,window,?_⟩
  intro team frame offsets live ports rows
  obtain ⟨sorted,padded,stops,_,_⟩ := window team frame offsets live ports
  rw [sorted,padded,stops,Nat.clog_pow 2 (tpl₁).chunkDepth (by decide)]
  exact ranks.toDescriptorRanks

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarPrivateFunding.lean
section

/-! # Private source bounds on the selected signed calendar -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

universe u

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
local_atom "arena" => cal.frozenTask grid qpos position chart reader chargeFit
local_atom "directory" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description

/-- The retained packet, scalar codes and sparse interpreter all use the actual
calendar's widths and original frozen arena. -/
theorem SignedCalendarAt.frozenPrivateFunding (funding : FrozenPrivateFundingAt cube b header (l+1)) :
    FrozenIntervalBudget S (l+1) r₁ d₁ T₁ copies₁ header ℓ₁ w₁ (E+2) (arena).p ∧
    (∀ z : paid.Entry, cube.scalarNumber paid (.inl z) ≤ (arena).p.report.gadgets-1) ∧
    (∀ z : BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width,
      cube.cubeID paid z ≤ (arena).p.report.gadgets-1) ∧
    SparseExterior.PrivateCallsAt 3076 (tableLimit paid) (breadth+10) (sourcePower+1)
      (16*(paid.count+1)) 1 (E+2) (l+1) r₁ ∧
    ((arena).p.report.gadgets-1).size+1 ≤ breadth*(logWidth r₁ (l+1)+1)^sourcePower ∧
    0 < w₁ ∧ w₁ ≤ l+1 ∧
    SignedTaskArena.scratchWindow (l+1) ≤ (arena).p.scratchStride ∧
    SignedTaskArena.burstWindow (l+1) ≤ (arena).p.burstStride := by
  obtain ⟨budget,scalar,table⟩ := funding.2 l size₁ initial₁ directory cap₁ ceiling₁
    (located₁).outputs w₁ (located₁).directories
  rw [grid.link_eq] at budget
  have fifth : TeamScales.width (l+1) (1/5) ≤ l+1 := by
    apply Nat.floor_le_of_le
    have size : 1 ≤ ((l+1 : ℕ):ℝ) := by exact_mod_cast Nat.succ_pos l
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le size (by norm_num : (1:ℝ)/5 ≤ 1)
  exact ⟨budget,scalar,table,cal.sparse,cal.sourceDigits,budget.scale.publicWord,
    budget.scale.wordFit.trans fifth,le_rfl,le_rfl⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalChargedPostProjection.lean
section

/-! # The argument and post-call part of a charged native visit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM CompactMachine CellMacro.Generator TeamContraction.ProcessorSlots
open RoutingISA.SignedTaskArena ScheduleClock

/-- The argument, input reader, and post executions of one original prefix,
with the same continuation register bank in each returned call. -/
def ChargedPost {R n w a b h K s : ℕ} (id : Cube.TableEntry a b h K s → ℕ)
    (U : Fin (R+1) → PinStart SparseExterior.driver n w) (budget : ℕ)
    (task : SignedTaskArena.Layout) (A : StartupArena)
    (entryWords indexBits dim subt P L F H : ℕ) (run : JointPrefix id U) (u : Fin (R+1)) : Prop :=
  let p := run u
  let input := afterRoute id U p
  let mac := install SparseExterior.driver n (U u).routines
  traceCost input.val.1+privateDirectoryTicks (U u).pub input.val.2.2≤budget ∧
  ReaderKept A entryWords indexBits (U u).memory ((U u).pins p.1).val.2.2 p.2.val.2.2 ∧
  ∀ call : Returns callOwnedCells (U u).pub mac p.2.val.2.1 p.2.val.2.2,
    ∀ z : Returns (finishExpansion signedOccurrences) (U u).pub mac call.val.2.1 call.val.2.2,
      Nonempty (PhysicalPost (teams:=R+1) (d:=dim) (width:=subt) u task P L F H
        (U u).pub mac call.val.2.1 call.val.2.2 z)


/-- Join the genuine front cost to the argument and post on this same return. -/
theorem ChargedPost.withFront {R n w a b h K s : ℕ} {id : Cube.TableEntry a b h K s → ℕ}
    {U : Fin (R+1) → PinStart SparseExterior.driver n w} {used : Fin (R+1) → ℕ}
    {cost : PhaseCharges} {task : SignedTaskArena.Layout} {A : StartupArena}
    {entryWords indexBits dim subt P L F H : ℕ} {run : JointPrefix id U} {u : Fin (R+1)}
    (post : ChargedPost id U cost.argumentsCalls task A entryWords indexBits dim subt P L F H run u)
    (front : used u+traceCost ((U u).pins (run u).1).val.1+
      traceCost (visits id U (run u)).profile.val.1+traceCost (visits id U (run u)).routing.val.1 ≤ cost.core+cost.before) :
    ChargedVisit id U used cost task A entryWords indexBits dim subt P L F H run u :=
  ⟨front,post⟩

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI

end
