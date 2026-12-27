-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalIssuedOriginImage
import OAI.Computability.BorderVNP.PackedCompiledEpochBoxRoster
import OAI.Computability.BorderVNP.DiagonalSignedCountWordRoom
import OAI.Computability.BorderVNP.PackedFrozenTapePreTransport
import OAI.Computability.BorderVNP.DiagonalPositiveHeaderReturns
import OAI.Computability.BorderVNP.DiagonalFrozenReportSiteRoom
import OAI.Computability.BorderVNP.PackedBundleHeaderCableTransport
import OAI.Computability.BorderVNP.DiagonalSourceReportVisitWords
import OAI.Computability.BorderVNP.PackedLocatedEmitterOperands
import OAI.Computability.BorderVNP.PackedSparseArgumentControls
import OAI.Computability.BorderVNP.DiagonalNativeTerminalCell
import OAI.Computability.BorderVNP.PackedNativeDemandCableCast
import OAI.Computability.BorderVNP.DiagonalDemandFreeOwner
import OAI.Computability.BorderVNP.DiagonalCalendarTaskRoom
import OAI.Computability.BorderVNP.DiagonalSignedDictionaryRoom
import OAI.Computability.BorderVNP.PackedNativeDemandDestination

set_option Elab.async true

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/PackedFrozenSignedOperandBounds.lean
section

/-! # Actual record operands of every attained signed cell, including its final incidence bindings -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.PhysicalEpochs Diagonal Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar EnrichedOuter TeamScales
open Inherited InheritedBank CellAddresses
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies header Q : ℕ} (plan : SeedPlan S n r d T copies header Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {key : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)
local_atom "axes" => Fintype.card (Cube D)
local_atom "tiles" => GridHosts.tileCount axes d
local_atom "leaf" => plan.frozenLeaf G order position W tag sites edges ports table x
local_atom "geometry" => (plan.execute G order position σ).choose.eval x
local_atom "seed" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geometry

local_atom "M" => plan.compiled.machine
local_atom "K₀" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local_atom "B₀" => initialMass (D:=D) n r d copies header
local_atom "key₀" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local_atom "scale₀" => S.publicProgramFactor^T * B₀
local_atom "coeff" => (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
local_atom "cap₀" => 15*scale₀
local_atom "scalar₀" => max (max (max 2 (max copies K₀)) (coeff*(scale₀+1))) (max 1 cap₀)
local_atom "B" => boundaryShape S (d+1) T

variable (seeds : ∀ h, ∀ i : Fin S.rounds,
    ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ) {ap C : ℕ} (oldPort : (Fin ((fan S)^T) × Fin (GridHosts.tileCount (Fintype.card (Cube D)) d)) ↪ Fin ap)
    {R t₁ pins₁ ell inner₁ : ℕ} {Wire : Type}
    (G₁ : Wiring R r t₁ pins₁ ell inner₁ n Wire)
    (count : (fan S)^T*copies=R+1)
    (hp : (fieldSewParams G₁ (Fintype.card (Cube D)) d).Valid)
    (code : (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin C)
    (hm : 0 < m)

local_atom "rows" => plan.compiled.privateSiteRows key₀ seeds
local notation3 (prettyPrint := false) "old" q => (M).terminalPrivatePrograms rows number leaf seed q

include hm in
/-- Every local numeric operand in each original attainable branch's installed
records fits the scalar bound, even on teams where the final route revisits a
cell. The term in padded sites charges the greatest relocated box ordinal. -/
theorem frozen_signed_packet_fields
    (installed : (leaf).val.pack.layout = (wiredGrid G₁ axes d order position).groupedRepeat
      (fun _ : Fin tiles => GridHosts.inputBlockWidth r n axes d) order copies)
    (q : (packHistory leaf (M).epoch T).Index) (dir : Directory.Layout) (room : 0<(B).sites) :
    let actual := ((packHistory leaf (M).epoch T).term q).val
    let net := enrichedSewnLayout G₁ axes d order position count M leaf installed q
    let final := enrichedSewnPrograms G₁ axes d order position count M leaf installed oldPort hp q (old q)
    let loc := fun v => code (reduceMove (EnrichedOuter.depth S (d+1) T) (actual.route.origin v))
    let phys := fun v => (final v).program
    let edge := FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp actual.rows.edge
    (∀ c, guessedSize net loc c+siteSize net loc c (fun v => (phys v).size)+suppliedSize net loc c ≤ cap₀) ∧
      ∀ (owner : Fin (B).sites → ℕ), (∀ v, owner (actual.rows.site v)=(loc v).val) →
        ∀ (c : Fin C) reports, ∀ rec ∈ (FinalCell.directory owner net (fun v => (loc v).val) actual.rows.site
          edge finProdFinEquiv.toEmbedding phys c.val reports).records,
          CellSparse.Packet.RecordFields rec (max cap₀ (B).sites+scalar₀+1) := by
  intro actual net final loc phys edge
  have bank := plan.frozenLeaf_bankCap G order position W tag sites edges ports table x
  have capacity := enrichedSewn_address_capacity G₁ axes d order position count M leaf installed oldPort hp q
    rows number seed code B₀ bank
  have born := (EnrichedOuter.Boundary.wiredSeedStatePrograms_bounds S W position tag sites edges ports copies table geometry 0).2.2
  have scalars (v : net.Site) := plan.compiled.terminalPrivatePrograms_localScalars_of_extent key₀ seeds number leaf
    seed hm B₀ (max 2 (max copies K₀)) bank born q v
  have staged (v : net.Site) : (phys v).ScalarBound scalar₀ := by
    have here : (phys v).ScalarBound (max (max (max 2 (max copies K₀)) (coeff*(scale₀+1)))
        (max 1 (phys v).size)) :=
      SewnField.sewnPrograms_scalarBound _ _ _ _ _ _ _ _ _ _ _ (old q) v (scalars v)
    intro a ha
    exact (here a ha).trans (max_le_max le_rfl (max_le_max le_rfl (capacity.2 v)))
  refine ⟨capacity.1,?_⟩
  intro owner owners c reports rec occurrence
  let publicDir := {dir with sites := tiles, entries := (fan S)^T*tiles}
  have cnt := scheduledBoxes_count publicDir (S:=S) (start:=d+1) (T:=T) rfl number room
  have boxes : (∑ i, (FinalCell.slots actual.rows.site (fun v => (phys v).boxes) i).length) ≤ (B).sites := by
    apply le_trans _ cnt
    apply Finset.sum_le_sum
    intro i _
    have slot := plan.frozen_signed_boxes_resolved G order position W tag sites edges ports table x rows number q dir room i
    exact le_of_eq ((congrArg List.length slot).symm.trans (List.length_map ..))
  have out := FinalCell.packet_recordFields net (fun v => (loc v).val) actual.rows.site edge finProdFinEquiv.toEmbedding
    owner phys owners (fun v => (final v).size) staged boxes c.val reports rec occurrence
  have stack : FinalCell.countBase net (fun v => (loc v).val) phys c.val ≤ cap₀ := by
    let previous := (flattenPack T actual.pack).layout
    let prior := old q
    let test := fun v : previous.Site => (loc v).val = c.val
    have same : test = (fun v : previous.Site => reduceMove (EnrichedOuter.depth S (d+1) T) (actual.route.origin v) = code.symm c) := by
      funext v
      exact propext (Fin.val_inj.trans code.eq_symm_apply.symm)
    have raw := (M).terminalPrivatePrograms_bankCap rows number leaf seed true B₀ bank q
    have mass : localRecords previous true prior.bankFields.prior prior.bankFields.payload test ≤ scale₀ := by
      rw [same]
      exact (Nat.le_add_left _ 1).trans (raw (code.symm c))
    exact (enrichedSewn_region_capacity G₁ axes d order position count M leaf installed oldPort hp q prior
      (fun v => (loc v).val) c.val).trans (Nat.mul_le_mul_left 15 mass)
  exact out.mono (Nat.add_le_add_right (Nat.add_le_add_right (max_le_max stack le_rfl) _) 1)

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenAttachedOperandBounds.lean
section

/-! # Address and record bounds on the attached hosts of the signed terminal emitter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.PhysicalEpochs Diagonal Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar EnrichedOuter TeamScales
open Inherited InheritedBank CellAddresses ExternalSew.FieldExport ExternalSew.GridHosts
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies header Q : ℕ} (plan : SeedPlan S n r d T copies header Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {key : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)
local_atom "axes" => Fintype.card (Cube D)
local_atom "tiles" => GridHosts.tileCount axes d
local_atom "leaf" => plan.frozenLeaf G order position W tag sites edges ports table x
local_atom "geometry" => (plan.execute G order position σ).choose.eval x
local_atom "seed" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geometry

local_atom "M" => plan.compiled.machine
local_atom "K₀" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local_atom "B₀" => initialMass (D:=D) n r d copies header
local_atom "key₀" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local_atom "scale₀" => S.publicProgramFactor^T * B₀
local_atom "coeff" => (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
local_atom "cap₀" => 15*scale₀
local_atom "scalar₀" => max (max (max 2 (max copies K₀)) (coeff*(scale₀+1))) (max 1 cap₀)
local_atom "B" => boundaryShape S (d+1) T

variable (seeds : ∀ h, ∀ i : Fin S.rounds,
    ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ) {C : ℕ}
    {R t₁ pins₁ ell inner₁ : ℕ} {Wire : Type}
    (G₁ : Wiring R r t₁ pins₁ ell inner₁ n Wire)
    (count : (fan S)^T*copies=R+1)
    (hp : (fieldSewParams G₁ (Fintype.card (Cube D)) d).Valid)
    (code : (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin C)
    (hm : 0 < m)


local_atom "oldPort" => Flat.portRows T (privatePorts S key₀ T)
local_atom "rows" => plan.compiled.privateSiteRows key₀ seeds
local notation3 (prettyPrint := false) "old" q => (M).terminalPrivatePrograms rows number leaf seed q
local_atom "p₁" => fieldSewParams G₁ axes d
local_atom "g₁" => GridHosts.inputBlockWidth r n axes d
local_atom "limit" => max cap₀ (B).sites+scalar₀+1

include hm in
/-- Room and validity for the private scalar fields on the address frame's
actual attachment rule. They are expressed on precisely the network, current
cell map, merged edges, grouped ports and local programs used by the frozen
terminal emitter. The output number of a real cell is needed only on
occupied row addresses. -/
theorem frozen_attached_packet_bounds {word gadgets : ℕ}
    (room : limit < 2^word) (counts : cap₀+gadgets*word ≤ 2^word)
    (installed : (leaf).val.pack.layout = (wiredGrid G₁ axes d order position).groupedRepeat
      (fun _ : Fin tiles => GridHosts.inputBlockWidth r n axes d) order copies)
    (q : (packHistory leaf (M).epoch T).Index) (dir : Directory.Layout) (sitePos : 0<(B).sites) :
    let state := ((packHistory leaf (M).epoch T).term q).val
    let before := (flattenPack T state.pack).layout
    let attached := attachedHosts G₁ Fintype.card_pos count before
    let lane := groupedLane G₁ tiles Fintype.card_pos ((fan S)^T) copies count
    let merged := mergedEdges p₁ hp state.rows.edge
    let ports := (finProdFinEquiv : FreeBlock R tiles ≃ Fin ((R+1)*tiles)).toEmbedding
    let net := finalLayout p₁ attached
    let progs := SewnField.sewnPrograms before lane attached.bundle (fun _ : FreeBlock R tiles => g₁)
      (freeLane hp.block (gridRoom G₁ Fintype.card_pos)) attached.groupOwner (attached.groupAligned hp.block (gridRoom G₁ Fintype.card_pos))
      state.rows.edge oldPort merged ports (old q)
    let cell := fun v => code (reduceMove (EnrichedOuter.depth S (d+1) T) (state.route.origin v))
    let stack := fun c => guessedSize net cell c+siteSize net cell c (fun v => (progs v).program.size)+suppliedSize net cell c
    (∀ c, stack c < 2^word) ∧ (∀ c, stack c+gadgets*word ≤ 2^word) ∧
      (∀ c, stack c ≤ cap₀) ∧
      ∀ (owner : Fin (B).sites → ℕ), (∀ v, owner (state.rows.site v)=(cell v).val) →
        ∀ (c : Fin C) reports, ∀ rec ∈ (FinalCell.directory owner net (fun v => (cell v).val) state.rows.site
          merged ports (fun v => (progs v).program) c.val reports).records, CellSparse.Packet.RecordFields rec limit := by
  intro state before attached lane merged ports
  have same : attached = enrichedBlockHosts G₁ axes d order position count M leaf installed q :=
    enrichedBlockHosts_attached G₁ axes d order position count M leaf installed q
  rw [same]
  intro net progs cell stack
  have all := plan.frozen_signed_packet_fields G order position W tag sites edges _ table x seeds number oldPort
    G₁ count hp code hm installed q dir sitePos
  have cap : cap₀ < 2^word := (le_max_left cap₀ (B).sites).trans_lt
    ((Nat.le_add_right _ scalar₀).trans_lt ((Nat.le_add_right _ 1).trans_lt room))
  exact ⟨fun c => (all.1 c).trans_lt cap,fun c => (Nat.add_le_add_right (all.1 c) _).trans counts,all.1,all.2⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenChosenOperandBounds.lean
section

/-! # Per-cell operand bounds on the actual emitted signed geometry -/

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

local_atom "L₀" => S.publicProgramFactor^T*initialMass (D:=D) n r d copies headerFactor
local_atom "K₀" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local_atom "coeff" => (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
local_atom "limit₀" => max (15*L₀) (boundaryShape S (d+1) T).sites +
  max (max (max 2 (max copies K₀)) (coeff*(L₀+1))) (max 1 (15*L₀))+1

variable (dir : Directory.Layout) (sitePos : 0<(boundaryShape S (d+1) T).sites) (cellPos : 0<cells)
local_atom "owner₁" => TerminalTable.cell F₂ cellPos ((source₂).eval input₁)
local_atom "extent" => fun c =>
  guessedSize finalN cells₁ c+siteSize finalN cells₁ c (fun v => (rawState v).program.size)+suppliedSize finalN cells₁ c

/-- Numerical record and count room on the actual decoded owners of this public history. -/
def FrozenChosenOperandRecords (gadgets digits : ℕ) : Prop :=
    (∀ c, extent c < 2^packetWidth) ∧ (∀ c, extent c+gadgets*digits ≤ 2^packetWidth) ∧
    ∃ limit : Fin cells → ℕ, (∀ c, limit c<2^packetWidth) ∧
      ∀ c : Fin cells, ∀ reports, ∀ rec ∈ (FinalCell.directory (fun i => (owner₁ i).val)
        finalN (fun v => (cells₁ v).val) (s₁).rows.site edge₁ port₁ (fun v => (rawState v).program)
        c.val reports).records, RecordFields rec (limit c)

include pw room hook dir sitePos in
/-- The real terminal's decoded owners give a field bound for every actual final-cell
record, for arbitrary appended report vectors. The limit and stack bounds use only
the chosen schedule's numerical room. -/
theorem frozen_chosen_operand_bounds (gadgets digits : ℕ) (digitWidth : digits≤packetWidth)
    (installed : (seed₀).val.pack.layout = (wiredGrid actual axes d order position).groupedRepeat
      (fun _ : Fin tiles => GridHosts.inputBlockWidth r n axes d) order copies)
    (fieldRoom : limit₀ < 2^packetWidth) (countSpace : 15*L₀+gadgets*packetWidth ≤ 2^packetWidth) :
    (∀ c, extent c < 2^packetWidth) ∧ (∀ c, extent c+gadgets*digits ≤ 2^packetWidth) ∧
    ∃ limit : Fin cells → ℕ, (∀ c, limit c<2^packetWidth) ∧
      ∀ c : Fin cells, ∀ reports, ∀ rec ∈ (FinalCell.directory (fun i => (owner₁ i).val)
        finalN (fun v => (cells₁ v).val) (s₁).rows.site edge₁ port₁ (fun v => (rawState v).program)
        c.val reports).records, RecordFields rec (limit c) := by
  have raw := plan.frozen_attached_packet_bounds G order position W tag sites edges ports table x seeds number
    actual count hp₁ cellNumber hm (word:=packetWidth) (gadgets:=gadgets) fieldRoom countSpace installed q dir sitePos
  have physical := (plan.frozen_signed_packet_geometry G order position W tag sites edges ports table x wr hm seeds number
    widths ord fit actual count cellNumber vf cf hg short pw extend room hook q).2.1
  have ids (v : (finalN).Site) : (owner₁ ((s₁).rows.site v)).val=(cells₁ v).val :=
    congrArg Fin.val (TerminalTable.cell_live F₂ finalN cells₁ (s₁).rows.site edge₁ port₁ (fun z => (rawState z).program)
      cellPos physical v)
  exact ⟨raw.1,fun c => (Nat.add_le_add_left (Nat.mul_le_mul_left gadgets digitWidth) (extent c)).trans (raw.2.1 c),
    fun _ => limit₀,fun _ => fieldRoom,raw.2.2.2 (fun i => (owner₁ i).val) ids⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenPreparedPacket.lean
section

/-! # Public packet publication on the actual frozen signed seed and its own native code -/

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

/-- Complete contents of the selected signed geometry output, expressed
with the natural control words of its installed task and the exact
interpreter directory at every real placed cell. -/
def FrozenPreparedImage (controlWords : Fin control → ℕ) (ram : ℕ → ℕ) : Prop :=
    Image F₂ old₁ id ((source₂).eval input₁) dest ram ∧
      (∀ i : Fin control, ram (controlsBase dest ((H₁).edges+(p₁).slots) cells J₁ live₁+i.val)=controlWords i) ∧
      Published directory₁ (tpl₁).publicDepth (tpl₁).chunkDepth at₁ hdr ptr₁ ((tpl₁).arguments args₁ field₁) ram ∧
      ∀ c : Fin cells,
        ((directory₁).privateWires c.castSucc = FinalCell.privateBits finalN (fun v => (cells₁ v).val) (fun v => (rawState v).program) c.val ∧
         (directory₁).reports c.castSucc = DiagonalTallyCellReports.countFields
           (FinalCell.countBase finalN (fun v => (cells₁ v).val) (fun v => (rawState v).program) c.val) gadgets digits) ∧
        ∀ slot pb db eb scratch burst bytes,
          ((directory₁).placed c.castSucc hdr slot body₁ pb db eb scratch burst bytes).directory =
            FinalCell.directory (fun i => (cell₁ i).val) finalN (fun v => (cells₁ v).val) (s₁).rows.site edge₁ port₁
              (fun v => (rawState v).program) c.val ((directory₁).reports c.castSucc)

include pw room hook in
/-- The original private-bit count and every reported count address can be
read on the frozen public geometry alone, before any team's guessed pin or
opaque description is evaluated. -/
theorem frozen_private_extent
    (sizeFit : ∀ c, guessedSize finalN cells₁ c+siteSize finalN cells₁ c (fun v => (rawState v).program.size)
      +suppliedSize finalN cells₁ c < 2^packetWidth)
    (c : Fin cells)
    (countRoom : guessedSize finalN cells₁ c+siteSize finalN cells₁ c (fun v => (rawState v).program.size)
      +suppliedSize finalN cells₁ c+gadgets*digits ≤ 2^packetWidth) :
    (directory₁).privateWires c.castSucc = externalBase finalN cells₁ c (fun v => (rawState v).program.size) ∧
      (directory₁).reports c.castSucc = DiagonalTallyCellReports.countFields
        (FinalCell.countBase finalN (fun v => (cells₁ v).val) (fun v => (rawState v).program) c.val) gadgets digits := by
  have physical := (plan.frozen_signed_packet_geometry G order position W tag sites edges ports table x wr hm seeds number
    widths ord fit actual count cellNumber vf cf hg short pw extend room hook q).2.1
  have observed := SignedFields.directory_real (a := (H₁).sites) (m := (H₁).edges+(p₁).slots) (n := live₁)
    (C := cells) (d := w) (k := k) («w» := packetWidth) (entries := J₁) F₂ boxes₁ old₁ arena stride gap desc gadgets digits ((source₂).eval input₁)
    saved₁ scp final₁ hs hf ((hist₁).eval read₁) ((feeds₁).binding.eval read₁) cell₁ bit₁ box₁ finalN cells₁
    (fun v => (rawState v).program) (s₁).rows.site edge₁ port₁ physical sizeFit c countRoom
  have same := FinalReports.bank_sizes finalN cells₁ (fun v => (rawState v).program) c
  exact ⟨observed.1.trans (congrArg₂ Nat.add same.1 same.2.1), observed.2⟩

include pw room hook in
/-- A returning path on the real code of this public history, with the joint
word of every team, yields the exact signed directory and all scalar-address
and report fields on the chosen packet. The opaque data are the actual
protected verifier factors on the named original tile of each source key. -/
theorem frozen_prepared_packet
    (sizeFit : ∀ c, guessedSize finalN cells₁ c+siteSize finalN cells₁ c (fun v => (rawState v).program.size)
      +suppliedSize finalN cells₁ c < 2^packetWidth)
    (countRoom : ∀ c, guessedSize finalN cells₁ c+siteSize finalN cells₁ c (fun v => (rawState v).program.size)
      +suppliedSize finalN cells₁ c+gadgets*digits ≤ 2^packetWidth)
    (wide : 2^(tpl₁).recordDepth≤2^(packetWidth+k))
    (boxRoom : (∑ i, (boxes₁ i).length)<2^packetWidth)
    (rowRoom : (scp).rows.length+(final₁).rows.length<2^packetWidth)
    (capRoom : tagCap<2^packetWidth) (three : 3<2^packetWidth)
    (known : ∀ i t, t∈boxWords (boxes₁ i) → t<2^packetWidth)
    (reportRows : ∀ c, (reports₁ c).length<2^packetWidth)
    (vectors : ∀ c r, r∈reports₁ c → r.length<2^packetWidth)
    (limit : Fin cells → ℕ) (limitRoom : ∀ c, limit c<2^packetWidth)
    (bounds : ∀ c : Fin cells, ∀ r ∈ (FinalCell.directory (fun i => (cell₁ i).val) finalN (fun v => (cells₁ v).val)
      (s₁).rows.site edge₁ port₁ (fun v => (rawState v).program) c.val ((directory₁).reports c.castSucc)).records,
      RecordFields r (limit c))
    (bufferRoom : at₁+2^(tpl₁).publicDepth<2^packetWidth) (descRoom : 2^(tpl₁).chunkDepth≤2^packetWidth) (headerRoom : hdr<2^packetWidth)
    {code : Code} {guess time hw : ℕ} {ok : Prop} {pub : Arg → Word hw} {mac : TeamOpcode.Macros hw 8}
    {bank : RoutingISA.Bank hw} {mem : Memory hw} {resident : (Fin guess → Bool) → Memory hw → Prop} (wfit : packetWidth≤hw)
    (paths : ProfilePaths code guess pub mac bank mem ok time dest (emittedWords aug (broadcastOrder (fan S) widths ord T)
      fit out₁ x code₁) resident)
    (run : Returns code pub mac bank mem) :
    let ram := readings run.val.2.2
    Image F₂ old₁ id ((source₂).eval input₁) dest ram ∧
      (∀ i : Fin control, ram (controlsBase dest ((H₁).edges+(p₁).slots) cells J₁ live₁+i.val)=(controls i).val) ∧
      Published directory₁ (tpl₁).publicDepth (tpl₁).chunkDepth at₁ hdr ptr₁ ((tpl₁).arguments args₁ field₁) ram ∧
      ∀ c : Fin cells,
        ((directory₁).privateWires c.castSucc = FinalCell.privateBits finalN (fun v => (cells₁ v).val) (fun v => (rawState v).program) c.val ∧
         (directory₁).reports c.castSucc = DiagonalTallyCellReports.countFields
           (FinalCell.countBase finalN (fun v => (cells₁ v).val) (fun v => (rawState v).program) c.val) gadgets digits) ∧
        ∀ slot pb db eb scratch burst bytes,
          ((directory₁).placed c.castSucc hdr slot body₁ pb db eb scratch burst bytes).directory =
            FinalCell.directory (fun i => (cell₁ i).val) finalN (fun v => (cells₁ v).val) (s₁).rows.site edge₁ port₁
              (fun v => (rawState v).program) c.val ((directory₁).reports c.castSucc) := by
  intro ram
  obtain ⟨historical,physical,occupied,used⟩ := plan.frozen_signed_packet_geometry G order position W tag sites edges ports
    table x wr hm seeds number widths ord fit actual count cellNumber vf cf hg short pw extend room hook q
  have resolved (i : Fin (H₁).sites) := plan.frozen_signed_boxes_resolved G order position W tag sites edges ports
    table x names number q dir sitePos i
  have constants (bit : Bool) : (source₂).eval input₁ (.inr bit)=bit := by
    rw [staged_constant]
    simp [withSewnFields,constants_eval]
  let direct := Retained.emitter F₂ ownerFits old₁ id (Retained.privateControls F₂ old₁ controls packet₁) source₂ keep₁
  have same : out₁ = direct := by
    simp only [frozenPacketEmitter,signedGridEmitter,frozenPrimary,select_id]
    rfl
  rw [same] at paths
  have observed := Terminal.prepared_packet (s := actualShape) (n := live₁) (C := cells) (d := w) (k := k)
    («w» := packetWidth) (t := w) (J := J₁) (P := live₁) (cap := tagCap) (q := qbits) (control := control) F₂ occupied₁ (fun _ => true) boxes₁ hist₁ signed₁ (.inr true)
    scp hs hf priv₁ reports₁ sw keyFits keyFits sitesFit keysFit (fun _ => Fin.last cells) ptr₁ pad hdr
    ownerFits old₁ id controls source₂ keep₁ aug (broadcastOrder (fan S) widths ord T) fit x code₁ cellPos finalN roles₁ port₁
    cells₁ (fun v => (rawState v).program) body₁ historical physical resolved sizeFit (fun v => (rawState v).size)
    (fun _ => rfl) occupied used wide boxRoom rowRoom capRoom three known reportRows vectors limit limitRoom bounds
    bufferRoom descRoom headerRoom wfit constants paths run
  refine ⟨observed.1,observed.2.2.1,observed.2.2.2.1,fun c => ⟨?_,observed.2.2.2.2 c⟩⟩
  exact SignedFields.directory_real (a := (H₁).sites) (m := (H₁).edges+(p₁).slots) (n := live₁)
    (C := cells) (d := w) (k := k) («w» := packetWidth) (entries := J₁) F₂ boxes₁ old₁ arena stride gap desc gadgets digits ((source₂).eval input₁)
    saved₁ scp final₁ hs hf ((hist₁).eval read₁) ((feeds₁).binding.eval read₁) cell₁ bit₁ box₁
    finalN cells₁ (fun v => (rawState v).program) (s₁).rows.site edge₁ port₁ physical sizeFit c (countRoom c)

/-- The four contiguous physical sections read from the signed packet on
this original history. The raw private views and complete ordered packet
words are available on the very same RAM return as the controls. -/
theorem frozen_prepared_words
    {hw guess timeBound : ℕ} {code : Code} {pub : Arg → Word hw} {mac : TeamOpcode.Macros hw 8}
    {bank : RoutingISA.Bank hw} {mem : Memory hw} {ok : Prop} {resident : (Fin guess → Bool) → Memory hw → Prop}
    (wfit : packetWidth≤hw)
    (paths : ProfilePaths code guess pub mac bank mem ok timeBound dest (emittedWords aug (broadcastOrder (fan S) widths ord T)
      fit out₁ x code₁) resident) (run : Returns code pub mac bank mem) :
    let ram := readings run.val.2.2
    Image F₂ old₁ id ((source₂).eval input₁) dest ram ∧
      (∀ i : Fin (cells+(J₁+cells)), ram (dest+((H₁).edges+(p₁).slots)*3+
        Packing.RoutingOutputs.count ((H₁).edges+(p₁).slots) cells J₁ live₁+i.val) =
          value (fun j => (privateViews F₂ old₁).eval ((source₂).eval input₁) (i,j))) ∧
      (∀ i : Fin control, ram (controlsBase dest ((H₁).edges+(p₁).slots) cells J₁ live₁+i.val)=(controls i).val) ∧
      ∀ i : Fin (Total (tpl₁).publicDepth (tpl₁).chunkDepth), ram (at₁+i.val) =
        value (fun j => (packet₁).eval read₁ (.inl (i,j))) := by
  intro ram
  have constants (bit : Bool) : (source₂).eval input₁ (.inr bit)=bit := by
    rw [staged_constant]
    simp [withSewnFields,constants_eval]
  let direct := Retained.emitter F₂ ownerFits old₁ id (Retained.privateControls F₂ old₁ controls packet₁) source₂ keep₁
  have same : out₁ = direct := by
    simp only [frozenPacketEmitter,signedGridEmitter,frozenPrimary,select_id]
    rfl
  rw [same] at paths
  exact Retained.packet_image_of_words F₂ ownerFits wfit old₁ id controls packet₁ source₂ keep₁ input₁
    constants dest run.val.2.2 (paths.words_of_return run)

/-- Every returning geometry on a real profile reads the inverse descriptor
rank for each start and exclusive-stop marker. The same fixed directory gives
the exact number of chunk rows on this particular original history. -/
theorem frozen_prepared_markerBounds (fixed : control=37) (bundleBits : ℕ)
    (wide : 2^(tpl₁).chunkDepth ≤ 2^packetWidth)
    {hw guess timeBound : ℕ} {code : Code} {pub : Arg → Word hw} {mac : TeamOpcode.Macros hw 8}
    {bank : RoutingISA.Bank hw} {mem : Memory hw} {ok : Prop} {resident : (Fin guess → Bool) → Memory hw → Prop}
    (wfit : packetWidth≤hw)
    (paths : ProfilePaths code guess pub mac bank mem ok timeBound dest (emittedWords aug (broadcastOrder (fan S) widths ord T)
      fit out₁ x code₁) resident) (run : Returns code pub mac bank mem) :
    (frozenPacketDirectories tpl₁ dest ((H₁).edges+(p₁).slots) J₁ live₁ bundleBits).MarkerBounds cells (readings run.val.2.2) ∧
      ((directory₁).referenceRows ptr₁).length=(tpl₁).chunkLabels.length := by
  have output := (plan.frozen_prepared_words G order position W tag sites edges ports table x wr hm number widths ord fit actual
    count cellNumber vf cf hg short extend q dir sitePos ownerFits arena stride gap desc gadgets digits controls hs hf keyFits
    sitesFit keysFit sw pad dest hdr wfit paths run).2.2.2
  let lim := descriptorBank at₁ (tpl₁).publicDepth+2^(tpl₁).chunkDepth
  have rank := (feeds₁).descriptor_room scp final₁ boxes₁ hs hf priv₁ reports₁ keyFits keyFits sitesFit
    (Nat.lt_trans (Nat.lt_succ_self cells) keysFit) sw (fun _ => le_rfl) (fun _ => Fin.last cells) ptr₁ pad at₁ hdr
    read₁ (readings run.val.2.2) wide lim le_rfl output
  have baseEq : at₁=Retained.packetBase dest ((H₁).edges+(p₁).slots) cells J₁ live₁ 37 :=
    congrArg (Retained.packetBase dest ((H₁).edges+(p₁).slots) cells J₁ live₁) fixed
  refine ⟨frozenPacketDirectories_of_inverse tpl₁ dest ((H₁).edges+(p₁).slots) J₁ live₁ bundleBits _ ?_,?_⟩
  · intro i
    rw [← baseEq]
    exact (rank i).1
  · exact directory_reference_count scp final₁ boxes₁ hs hf priv₁ reports₁ args₁ ((hist₁).eval read₁)
      ((feeds₁).binding.eval read₁) cell₁ bit₁ box₁ ptr₁

/-- The physical inverse descriptor sort strictly separates the last marker of
each earlier cell from the first marker of every later one. The public inverse
sort and every cell, including the spare, use this same returned RAM. -/
theorem frozen_prepared_ranks
    (publicRoom : at₁+2^(tpl₁).publicDepth<2^packetWidth)
    (wide : 2^(tpl₁).chunkDepth≤2^packetWidth) (headerRoom : hdr<2^packetWidth) (one : 1<2^packetWidth)
    {hw guess timeBound : ℕ} {code : Code} {pub : Arg → Word hw} {mac : TeamOpcode.Macros hw 8}
    {bank : RoutingISA.Bank hw} {mem : Memory hw} {ok : Prop} {resident : (Fin guess → Bool) → Memory hw → Prop}
    (wfit : packetWidth≤hw)
    (paths : ProfilePaths code guess pub mac bank mem ok timeBound dest (emittedWords aug (broadcastOrder (fan S) widths ord T)
      fit out₁ x code₁) resident) (run : Returns code pub mac bank mem) :
    CellPacketGeometry.PacketRanks (cells+1) (cells+1+(CellPacketGeometry.Schema.coords (tpl₁).chunkLabels.length).length)
      (tpl₁).publicDepth (tpl₁).chunkDepth at₁ (readings run.val.2.2) := by
  have output := (plan.frozen_prepared_words G order position W tag sites edges ports table x wr hm number widths ord fit actual
    count cellNumber vf cf hg short extend q dir sitePos ownerFits arena stride gap desc gadgets digits controls hs hf keyFits
    sitesFit keysFit sw pad dest hdr wfit paths run).2.2.2
  exact (feeds₁).ordered_descriptor_ranks scp final₁ boxes₁ hs hf priv₁ reports₁ keyFits keyFits sitesFit
    keysFit sw (fun _ => le_rfl) (fun _ => Fin.last cells) ptr₁ pad at₁ hdr read₁ (readings run.val.2.2)
    publicRoom wide headerRoom one output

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

/-- The task builder reads its two real-cell marker bounds, all descriptor
chunk positions and the two source-bundle banks from the *same* returning RAM.
The physical directory and its word addresses were selected before the profile. -/
theorem frozen_bundle_directory_return (fixed : control=37) (wide : 2^(tpl₁).chunkDepth≤2^packetWidth)
    {hw guess timeBound : ℕ} {code : Code} {pub : Arg → Word hw} {mac : TeamOpcode.Macros hw 8}
    {bank : RoutingISA.Bank hw} {mem : Memory hw} {ok : Prop} {resident : (Fin guess → Bool) → Memory hw → Prop}
    (wfit : packetWidth≤hw)
    (paths : ProfilePaths code guess pub mac bank mem ok timeBound dest (emittedWords aug (broadcastOrder (fan S) widths ord T)
      fit fullEmit x code₁) resident) (run : Returns code pub mac bank mem) :
    let dirs := frozenPacketDirectories tpl₁ dest ((H₁).edges+(p₁).slots) J₁ live₁ bundleBits
    let ram := readings run.val.2.2
    dirs.MarkerBounds cells ram ∧ ((directory₁).referenceRows ptr₁).length=(tpl₁).chunkLabels.length ∧
      ∀ i : Fin (2^bundleBits+2^bundleBits), ram (dirs.bundlePayload+i.val) =
        value (fun z => (CellPacketGeometry.geometry bankSource).eval ((source₂).eval input₁) (.inl (i,z))) := by
  intro dirs ram
  have split := ProfilePaths.split_headerBanks aug (broadcastOrder (fan S) widths ord T) fit x code₁ out₁ source₂
    banks F₂ old₁ desc gap shapes bankValid paths
  obtain ⟨ranks,refs⟩ := plan.frozen_prepared_markerBounds G order position W tag sites edges ports table x wr hm
    number widths ord fit actual count cellNumber vf cf hg short extend q dir sitePos cellPos ownerFits arena stride gap desc
    gadgets digits controls hs hf keyFits sitesFit keysFit sw pad dest hdr fixed bundleBits wide wfit split.1 run
  refine ⟨ranks,refs,fun i => ?_⟩
  have start : dirs.bundlePayload=dest+packetSize := by
    have loc := (frozenPacketDirectories_locations tpl₁ dest ((H₁).edges+(p₁).slots) J₁ live₁ bundleBits).2.2.2.1
    exact loc.trans (congrArg (fun c : ℕ => dest+signedGridOutputCount ((H₁).edges+(p₁).slots)
      cells J₁ live₁ c (Total (tpl₁).publicDepth (tpl₁).chunkDepth)) fixed.symm)
  rw [start]
  exact split.2 run i

include pw room hook in
/-- The real placed cell retains the private width and report-vector addresses
of this selected public history at its global ordinal in the deployed table. -/
theorem frozen_placed_extent
    (pl : Fin (cells+1) → RoutingISA.CellPacket.Placed (Fin J₁))
    (shape : RoutingISA.TypedBatch.SourceShape pl directory₁)
    (sizeFit : ∀ c, guessedSize finalN cells₁ c+siteSize finalN cells₁ c (fun v => (rawState v).program.size)
      +suppliedSize finalN cells₁ c < 2^packetWidth)
    (c : Fin cells)
    (countRoom : guessedSize finalN cells₁ c+siteSize finalN cells₁ c (fun v => (rawState v).program.size)
      +suppliedSize finalN cells₁ c+gadgets*digits ≤ 2^packetWidth) :
    (Terminal.placeAt pl c.val).privateWires = externalBase finalN cells₁ c (fun v => (rawState v).program.size) ∧
      (Terminal.placeAt pl c.val).reports = DiagonalTallyCellReports.countFields
        (FinalCell.countBase finalN (fun v => (cells₁ v).val) (fun v => (rawState v).program) c.val) gadgets digits := by
  have actual : (directory₁).privateWires c.castSucc = externalBase finalN cells₁ c (fun v => (rawState v).program.size) ∧
      (directory₁).reports c.castSucc = DiagonalTallyCellReports.countFields
        (FinalCell.countBase finalN (fun v => (cells₁ v).val) (fun v => (rawState v).program) c.val) gadgets digits := by
    apply frozen_private_extent <;> assumption
  have ordinal : Terminal.placeAt pl c.val=pl c.castSucc :=
    congrArg pl (Fin.ext (Nat.min_eq_left c.isLt.le))
  rw [ordinal,shape.privateWires,shape.reports]
  exact actual

local_atom "loaded₁" => S.publicProgramFactor^T*initialMass (D:=D) n r d copies headerFactor
local_atom "birth₁" => max 2 (max copies (seedBoxCapacity n r axes d (Fintype.card (Direction axes))))
local_atom "coefficient₁" => (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
local_atom "scalar₁" => max (15*loaded₁) (H₁).sites +
    max (max birth₁ (coefficient₁*(loaded₁+1))) (max 1 (15*loaded₁))+1
local_atom "stack₁" => fun c =>
  guessedSize finalN cells₁ c+siteSize finalN cells₁ c (fun v => (rawState v).program.size)+suppliedSize finalN cells₁ c
local notation3 (prettyPrint := false) "output₁" depth => signedGridOutputCount ((H₁).edges+(p₁).slots) cells J₁ live₁ 37
  (Total (tpl₁).publicDepth (tpl₁).chunkDepth) + (2^depth+2^depth)

include pw room hook in
/-- All numerical premises of the returning signed-packet theorem for the
installed seed. The scalar and row certificates are chosen on the schedule;
the address check is the stop of the complete native allocation. -/
theorem frozen_packet_operands {H E A : ℕ}
    (digitsChoice : digits=packetWidth) (capChoice : tagCap=ProgramSchemas.signedTagCapacity (e:=e))
    (controlChoice : control=37)
    (input : Diagonal.SignedPacketInputBounds S (d+1) T cells live₁ w packetWidth H E A gadgets fmt publicDir rfl number)
    (numbers : Diagonal.FrozenPacketNumerals e number gadgets hdr packetWidth scalar₁ loaded₁)
    (installed : (seed₀).val.pack.layout = (wiredGrid actual axes d order position).groupedRepeat
      (fun _ : Fin tiles => GridHosts.inputBlockWidth r n axes d) order copies)
    (fresh gates bundleBits : ℕ)
    (destination : GeometryAdvice.Allocation.dest fresh reserve gates (output₁ bundleBits) packetWidth=dest)
    (address : GeometryAdvice.Allocation.stop fresh reserve gates (output₁ bundleBits) packetWidth packetWidth<2^packetWidth) :
    (∀ c, stack₁ c < 2^packetWidth) ∧ (∀ c, stack₁ c+gadgets*digits ≤ 2^packetWidth) ∧
    2^(tpl₁).recordDepth ≤ 2^(packetWidth+k) ∧ (∑ i, (boxes₁ i).length)<2^packetWidth ∧
    (scp).rows.length+(final₁).rows.length<2^packetWidth ∧ tagCap<2^packetWidth ∧ 3<2^packetWidth ∧
    (∀ i t, t∈boxWords (boxes₁ i) → t<2^packetWidth) ∧
    (∀ c, (reports₁ c).length<2^packetWidth) ∧ (∀ c r, r∈reports₁ c → r.length<2^packetWidth) ∧
    ∃ limit : Fin cells → ℕ, (∀ c, limit c<2^packetWidth) ∧
    (∀ c : Fin cells, ∀ row ∈ (FinalCell.directory (fun i => (cell₁ i).val) finalN (fun v => (cells₁ v).val)
      (s₁).rows.site edge₁ port₁ (fun v => (rawState v).program) c.val ((directory₁).reports c.castSucc)).records,
      RecordFields row (limit c)) ∧
    at₁+2^(tpl₁).publicDepth < 2^packetWidth ∧ 2^(tpl₁).chunkDepth≤2^packetWidth ∧ hdr<2^packetWidth := by
  subst digits tagCap control
  have fragments : 2*(H₁).edges+6*(R+1)*tiles=2*(H₁).edges+6*live₁ := by rw [Nat.mul_assoc 6]
  have cables : (H₁).edges+(p₁).slots=(H₁).edges+4*live₁ := by
    change (H₁).edges+4*(R+1)*tiles=(H₁).edges+4*live₁
    rw [Nat.mul_assoc 4]
  obtain ⟨depth,boxes,rows,cap,three,words,reports,vectors,addresses⟩ :=
    input.emitter_words numbers sitePos _ _ fragments cables hs hf
  have loc := addresses fresh reserve gates bundleBits address
  rw [destination] at loc
  obtain ⟨sizes,counts,limit,limits,bounds⟩ := plan.frozen_chosen_operand_bounds G order position W tag sites edges ports
    table x wr hm seeds number widths ord fit actual count cellNumber vf cf hg short pw extend room hook q dir sitePos cellPos
    gadgets packetWidth le_rfl installed numbers.operands numbers.counts
  exact ⟨sizes,counts,Nat.pow_le_pow_right (by decide) (depth.trans (Nat.le_add_right ..)),boxes,rows,cap,three,words,
    reports,vectors,limit,limits,(fun c => bounds c _),loc⟩

include pw room hook in
/-- Reindex the attained private bank of the emitted directory by the
original network's extents. The inverse leaves every submitted cell's
ordered private bit string unchanged. -/
theorem frozen_submitted_bank {Private : Type}
    (bank : Private ≃ ((c : Fin cells) → Fin ((directory₁).privateWires c.castSucc) → Bool))
    (read : Private → Fin cells → List Bool)
    (original : ∀ bits c, read (bank.symm bits) c=List.ofFn (bits c))
    (sizeFit : ∀ c, guessedSize finalN cells₁ c+siteSize finalN cells₁ c (fun v => (rawState v).program.size)
      +suppliedSize finalN cells₁ c < 2^packetWidth)
    (countRoom : ∀ c, guessedSize finalN cells₁ c+siteSize finalN cells₁ c (fun v => (rawState v).program.size)
      +suppliedSize finalN cells₁ c+gadgets*digits ≤ 2^packetWidth) :
    ∃ E : Private ≃ ((c : Fin cells) → Fin (externalBase finalN cells₁ c (fun v => (rawState v).program.size)) → Bool),
      ∀ bits c, read (E.symm bits) c=List.ofFn (bits c) := by
  have same (c : Fin cells) : (directory₁).privateWires c.castSucc = externalBase finalN cells₁ c (fun v => (rawState v).program.size) := by
    have actual : (directory₁).privateWires c.castSucc = externalBase finalN cells₁ c (fun v => (rawState v).program.size) ∧
        (directory₁).reports c.castSucc = DiagonalTallyCellReports.countFields
          (FinalCell.countBase finalN (fun v => (cells₁ v).val) (fun v => (rawState v).program) c.val) gadgets digits := by
      apply frozen_private_extent <;> first | assumption | exact countRoom c
    exact actual.1
  let reindex := Equiv.piCongrRight fun c : Fin cells => Equiv.arrowCongr (finCongr (same c)) (Equiv.refl Bool)
  refine ⟨bank.trans reindex,?_⟩
  intro bits c
  change read (bank.symm (reindex.symm bits)) c=_
  rw [original]
  have eqBits {i j : ℕ} (h : i=j) (v : Fin j → Bool) :
      List.ofFn (fun k => v (Fin.cast h k))=List.ofFn v := by
    subst j
    rfl
  exact eqBits (same c) (bits c)

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/PackedFrozenChosenPacket.lean
section

/-! # Cell and bundle output at a genuine return of the chosen signed program -/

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
open Diagonal DiagonalResidueRAM Branch TeamContraction.ProcessorSlots RoutingISA.Pins GeometryAdvice GeometryFrameEncoding
attribute [local instance] portFintype
set_option maxHeartbeats 12800000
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
local_atom "rawState" => sewnPrograms N₀ lane₁ (h₁).bundle (fun _ : FreeBlock R tiles => g₁)
    (freeLane hg (gridRoom actual Fintype.card_pos)) (h₁).groupOwner ((h₁).groupAligned hg (gridRoom actual Fintype.card_pos))
    (s₁).rows.edge oldPort edge₁ port₁ prior₁
local_atom "scp" => (epochFormat).schema.append
  (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*tiles) w)

open private oldWire staged_old from OAI.Computability.BorderVNP.PackedNativeDemandDestination
open private profilePaths_eq from OAI.Computability.BorderVNP.PackedHistoryChosenProjectedReserved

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

variable {scalar : Type} [Fintype scalar] {supplement : scalar → K} {characteristic lenPred candidate : ℕ}
    {order₂ : Fin (lenPred+1) × Bool ≃ Fin (2*(lenPred+1))}
    {field : CommonField e supplement characteristic lenPred candidate order₂} {chart : AdvisedBranch field}
    [Fact field.p.Prime] [Algebra (ZMod field.p) chart.E] {mult tally wordBits pinWidth pc regs routines spare sortExp : ℕ}
    (reader : ChosenReader chart (R+1) r mult tally wordBits pinWidth)
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc regs 32 routines)
    (data : SiteData R r regs 32 wordBits spare) (fitSite : fitsWith physical regs 32 r wordBits spare R ell n sortExp)
    (valuation entry totals : Fin (R+1) → ℕ) (old : Fin (R+1) → Fin 81 → Word wordBits)
    (wireLayout : Routing.WireLayout (R+1) r ell) (ceiling : ℕ)
    (bootStripe : GeometryAdvice.Stripe) (bootBits : Fin (R+1) → List Bool)
    (descriptors : Fin dir.entries → Fin dir.description → Bool)
    {cubeAxes symbols cap claimsDim : ℕ} (rawHeader : JointHeader.PositiveFields reserve cubeAxes symbols cap (R+1) claimsDim tally)
local_atom "pinCount" => (pairedTableParameters (lenPred+1) candidate+2)*pinWidth
local_atom "early" => reader.startupArenaWith (n:=n) (reg:=regs) physical spare ell wireLayout.header
local_atom "fresh" => (early).next+7*dir.candidates
local_atom "order₁" => broadcastOrder (fan S) widths ord T
local_atom "tab" => reservedGeometryTable aug order₁ fit fullEmit x ceiling
local_atom "off" => (early).literal/4
local_atom "stripeWidth" => GeometryAdviceRate.stripeWidth
  (GeometryOutput.packetCount reserve (Table.size tab) fullSize packetWidth*wordBits) r
local_atom "stripe" => Allocation.stripe fresh reserve (Table.size tab) fullSize packetWidth off stripeWidth
local_atom "ext" => fun u : Fin (R+1) =>
  Allocation.fields (old u) fresh reserve (Table.size tab) fullSize packetWidth off stripeWidth
local_atom "place" => fun u : Fin (R+1) =>
  ReaderPlacement.inArena early (valuation u) (entry u) (totals u) (ext u)
local_atom "geomBits" => fun _ : Fin (R+1) => GeometryAdvice.serialized (GeometryAdvice.packet («w» := wordBits)
  fresh (Allocation.packed fresh reserve (Table.size tab) fullSize packetWidth wordBits) tab
  (fun i => (early).broadcastBase+1+Fin.val i))
local_atom "site" => reader.startupSitesWith physical P data place fitSite dir bootStripe stripe
  bootBits geomBits descriptors wireLayout.header
local_atom "linkWiring" => wiringWith physical P site pinCount ell n sortExp fitSite

include pw room hook in
/-- Every return from the selected program on this shared header publishes the
real cell packet, routing and sorted bundle banks for exactly its original history. -/
theorem frozen_chosen_packet
    (sizeFit : ∀ c, guessedSize finalN cells₁ c+siteSize finalN cells₁ c (fun v => (rawState v).program.size)
      +suppliedSize finalN cells₁ c < 2^packetWidth)
    (countRoom : ∀ c, guessedSize finalN cells₁ c+siteSize finalN cells₁ c (fun v => (rawState v).program.size)
      +suppliedSize finalN cells₁ c+gadgets*digits ≤ 2^packetWidth)
    (wide : 2^(tpl₁).recordDepth≤2^(packetWidth+k))
    (boxRoom : (∑ i, (boxes₁ i).length)<2^packetWidth)
    (rowRoom : (scp).rows.length+(final₁).rows.length<2^packetWidth)
    (capRoom : tagCap<2^packetWidth) (three : 3<2^packetWidth)
    (known : ∀ i t, t∈boxWords (boxes₁ i) → t<2^packetWidth)
    (reportRows : ∀ c, (reports₁ c).length<2^packetWidth)
    (vectors : ∀ c r, r∈reports₁ c → r.length<2^packetWidth)
    (limit : Fin cells → ℕ) (limitRoom : ∀ c, limit c<2^packetWidth)
    (bounds : ∀ c : Fin cells, ∀ r ∈ (FinalCell.directory (fun i => (cell₁ i).val) finalN (fun v => (cells₁ v).val)
      (s₁).rows.site edge₁ port₁ (fun v => (rawState v).program) c.val ((directory₁).reports c.castSucc)).records,
      RecordFields r (limit c))
    (bufferRoom : at₁+2^(tpl₁).publicDepth<2^packetWidth) (descRoom : 2^(tpl₁).chunkDepth≤2^packetWidth) (headerRoom : hdr<2^packetWidth)
    (gateFit : (geometryTable aug order₁ fit fullEmit x).size≤ceiling)
    (geometryDest : Allocation.dest fresh reserve ceiling fullSize packetWidth=dest)
    (lenFits : rawHeader.bits.length=wireLayout.header) (wire : HeaderExterior wireLayout rawHeader.bits)
    (u : Fin (R+1)) (pin : Fin pinCount → Bool) (mac : TeamOpcode.Macros wordBits 8) (bank : RoutingISA.Bank wordBits)
    (regions : JointRoom dir (freeStartWith physical r 32 regs wordBits n) spare bootStripe stripe)
    (copiesFit : reader.packetBitCount≤r) (wfit : packetWidth≤wordBits)
    (endFits : Allocation.stop fresh reserve ceiling fullSize packetWidth wordBits<2^wordBits) (encoded : code₁=rawHeader.profile) :
    let op := reader.siteOperandsWith physical P data place fitSite wireLayout.header u
    let pk := reader.packetAt (place u)
    let pub := (site).publicWords u
    let fs := (linkWiring).processorFields u pin wire.val op.layout.ibase op.layout.hbase op.layout.starbase
    let bc := (linkWiring).transferFrame u wireLayout.header op.broadcastBase
    let initial := RAMMemory.initialMemory fs.header.length (TeamTapeInputEmit.headerWord wordBits fs.header)
    let timeBound := jointBudget pk.bits.length wordBits+bc.readTicks+2+
      ((pinSetup.slots+17*op.layout.count+1)+GeometryAdviceRate.ticks ceiling reserve fullSize packetWidth wordBits)
    let arg := adviceOffsetWith physical r 32 regs wordBits n
    ∃ pf : Pins.ProcessorFields ((early).operands u arg pk).layout,
      ProfilePaths (withStartup pinGeometry) op.layout.guessWidth pub mac bank initial True timeBound dest
        (emittedWords aug order₁ fit fullEmit x code₁) (BootResidence (F:=pf) early u arg pk bc op.advice pub mac
          rawHeader.bits initial bank) ∧
      ∀ ret : Returns (withStartup pinGeometry) pub mac bank initial, let ram := readings ret.val.2.2
        Image F₂ old₁ id ((source₂).eval input₁) dest ram ∧
          (∀ i : Fin control, ram (controlsBase dest ((H₁).edges+(p₁).slots) cells J₁ live₁+i.val)=(controls i).val) ∧
          Published directory₁ (tpl₁).publicDepth (tpl₁).chunkDepth at₁ hdr ptr₁ ((tpl₁).arguments args₁ field₁) ram ∧
          (∀ i : Fin (2^bundleBits+2^bundleBits), ram (dest+packetSize+i.val) = value (fun h =>
            (CellPacketGeometry.geometry bankSource).eval ((source₂).eval input₁) (.inl (i,h)))) ∧
          ∀ c : Fin cells,
            ((directory₁).privateWires c.castSucc = FinalCell.privateBits finalN (fun v => (cells₁ v).val) (fun v => (rawState v).program) c.val ∧
             (directory₁).reports c.castSucc = DiagonalTallyCellReports.countFields
               (FinalCell.countBase finalN (fun v => (cells₁ v).val) (fun v => (rawState v).program) c.val) gadgets digits) ∧
            ∀ slot pb db eb scratch burst bytes,
              ((directory₁).placed c.castSucc hdr slot body₁ pb db eb scratch burst bytes).directory =
                FinalCell.directory (fun i => (cell₁ i).val) finalN (fun v => (cells₁ v).val) (s₁).rows.site edge₁ port₁
                  (fun v => (rawState v).program) c.val ((directory₁).reports c.castSucc) := by
  intro op pk pub fs bc initial timeBound arg
  obtain ⟨pf,all⟩ := reader.frozen_profile_chosen_paths physical P data fitSite valuation entry totals old wireLayout
    plan G order position W tag sites edges ports table x wr hm widths ord fit fullEmit dir ceiling bootStripe bootBits
    descriptors rawHeader gateFit lenFits wire u pin mac bank regions copiesFit wfit endFits q encoded
  have moved := profilePaths_eq all Iff.rfl rfl geometryDest rfl
  refine ⟨pf,moved,?_⟩
  intro ret ram
  have split := ProfilePaths.split_headerBanks aug order₁ fit x code₁ out₁ source₂ banks F₂ old₁ desc gap shapes bankValid moved
  obtain ⟨img,controlsAt,published,content⟩ := plan.frozen_prepared_packet G order position W tag sites edges ports
    table x wr hm seeds number widths ord fit actual count cellNumber vf cf hg short pw extend room hook q dir
    sitePos cellPos ownerFits arena stride gap desc gadgets digits controls hs hf keyFits sitesFit keysFit sw pad dest hdr
    sizeFit countRoom wide boxRoom rowRoom capRoom three known reportRows vectors limit limitRoom bounds bufferRoom
    descRoom headerRoom wfit split.1 ret
  exact ⟨img,controlsAt,published,split.2 ret,content⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarPacketNumerals.lean
section

/-! # Packet admission for the deployed calendar, original query and signed literal -/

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
local_atom "fmt₁" => Boundary.seedFormat tape₁ order₁ position copies₁

include grid in
/-- Both literal schema admissions use the calendar's selected query, exact
replica count, actual free directory and canonical paid factor numbers. -/
theorem SignedCalendarAt.frozenPacketInputs :
    SignedPacketInputBounds S (d₁+1) T₁ cells₁ live₁ short₁ w₁ (logWidth (r₁) (l+1)) E coeff hooks₁ fmt₁
      { dir₁ with sites := tiles, entries := J₁ } rfl num₁ := by
  have literal := (grid.template_directory (pins₁) (geo₁)).1
  exact grid.packet_inputs φ q adv c charge factor coeff cal.output tape₁ literal grid.link_eq.symm order₁ position description

/-- The last cell-packet and original-bundle output of this particular
frozen table fits below the same word ceiling that its actual reader uses. -/
theorem SignedCalendarAt.frozenPacketAllocation :
    Allocation.stop ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁ w₁ < 2^w₁ := by
  have stopped := ((located₁).startup chart reader chargeFit).2.2.2.2.2.1
  have arena := reader.frozenTask_startupArena (geo₁) (ℓ₁) (layout₁).header
  have headerEq := (cal.frozenLayout_fields chart reader chargeFit).1
  conv_rhs at arena => rw [headerEq,←grid.link_eq]
  have dirEq := (grid.template_directory (pins₁) (geo₁)).2
  let bound (A : StartupArena) (dir : Directory.Layout) :=
    Allocation.stop (A.next+7*dir.candidates) cap₁ ceiling₁ (located₁).outputs w₁ w₁ < 2^w₁
  exact (congrArg₂ bound arena dirEq).mpr stopped

local_atom "shape₁" => boundaryShape S (d₁+1) T₁
local_atom "cables₁" => (shape₁).edges+4*(R₁+1)*tiles
local_atom "sources₁" => (ProgramSchemas.epoch S (d₁+1) short₁ fmt₁ T₁).schema.append
  (Sewn.schema (2*(shape₁).edges+6*(R₁+1)*tiles) short₁)
local_atom "last₁" => FinalTies.tieSchema cables₁ live₁ w₁
local_atom "boxes₁" => scheduledBoxes dir₁ rfl num₁ grid.sites_pos
local_atom "priv₁" => FinalReports.Spare.priv (C:=cells₁) (g:=hooks₁) (digits:=w₁) (E:=Fin J₁)
local_atom "reports₁" => FinalReports.Spare.reports (C:=cells₁) (g:=hooks₁) (digits:=w₁) (E:=Fin J₁)
local_atom "tagCap₁" => ProgramSchemas.signedTagCapacity (e:=paid)
local_atom "marked₁" => BottomReports.BundleSort.markedDepth cells₁ J₁
local notation3 (prettyPrint := false) "tpl₁" "(" hs "," hf ")" => template sources₁ last₁ boxes₁ hs hf priv₁ reports₁
local notation3 (prettyPrint := false) "size₂" "(" hs "," hf ")" => signedGridOutputCount cables₁ cells₁ J₁ live₁ 37
  (Total (tpl₁(hs,hf)).publicDepth (tpl₁(hs,hf)).chunkDepth)+(2^marked₁+2^marked₁)

include grid in
/-- Tags of every stored and every final row on this deployed calendar. -/
theorem SignedCalendarAt.frozenPacketTags :
    (∀ j, ((sources₁).tags j).length≤tagCap₁) ∧ (∀ j, ((last₁).tags j).length≤tagCap₁) := by
  have bound := cal.frozenPacketInputs grid position grid.sites_pos
  dsimp only at bound
  rw [←Nat.mul_assoc 6 (R₁+1) tiles,←Nat.mul_assoc 4 (R₁+1) tiles] at bound
  exact ⟨bound.2.2.2.2.choose,bound.2.2.2.2.choose_spec.choose⟩

/-- The actual lowered arity, including both appended arrays, agrees with
the packet whose terminal directories and private rows are certified. -/
theorem SignedCalendarAt.frozenPacketOutputs
    (hs : ∀ j, ((sources₁).tags j).length≤tagCap₁) (hf : ∀ j, ((last₁).tags j).length≤tagCap₁) :
    (located₁).outputs = size₂(hs,hf) := by rfl


/-- At each history of the actual signed deployment, store the checked bounds
for the canonical public and opaque packet. The proof in `.down` supplies
all typed operands of the concrete native publication on this history. -/
noncomputable def SignedCalendarAt.frozenPacketOperandsFor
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
  let labels := cal.frozenPacketTags grid position
  let owners := Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
  let widths := fun i => Fintype.card (Machine.Guess S (d₁+1) (fun _ _ => short₁) i)
  let slots := fun i => Fintype.equivFin (Machine.Guess S (d₁+1) (fun _ _ => short₁) i)
  let sourceBounds := grid.source_bounds
  let installed := (plan.frozen_leaf_installed tape₁ order₁ position witness tag sites edges ports values x).trans
    (SewnTape.native_grid_installed order₁ position prog₁ hw data (geo₁).fits)
  let certificate := grid.packetNumerals w₁ small.2.2.2.1
  let outputs := cal.frozenPacketOutputs grid qpos position chart reader chargeFit labels.1 labels.2
  let address := cal.frozenPacketAllocation grid qpos position chart reader chargeFit
  let fresh := (initial₁).next+7*(dir₁).candidates
  let origin := Allocation.dest fresh cap₁ ceiling₁ (located₁).outputs w₁
  fun hist : (packHistory before plan.compiled.machine.epoch T₁).Index =>
    PLift.up (plan.frozen_packet_operands tape₁ order₁ position witness tag sites edges ports values x wr hm
      (fun h i z => (RowTrace.seedNumber S (d₁+1) h i z).val) num₁ widths slots (plan.profile_order_fits widths slots)
      actual grid.count owners small.2.2.2.2.2 (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self cells₁) small.2.2.2.2.1))
      grid.block_pos (grid.block_le.trans_eq grid.link_eq) sourceBounds.1 small.2.2.2.1 sourceBounds.2 fit.2.2.2.1
      hist dir₁ grid.sites_pos (by exact Fintype.card_pos (α := Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1)))
      (task₁).cube.cellBank (task₁).cube.cellStride (task₁).p.privateGap description hooks₁ w₁ labels.1 labels.2
      origin (header*logWidth (r₁) (l+1)) rfl rfl rfl inputs certificate installed fresh ceiling₁ marked₁
      (congrArg (fun o => Allocation.dest fresh cap₁ ceiling₁ o w₁) outputs.symm)
      (outputs ▸ address))

/-- Specialize the same calibrated deployment to the zero semantic seed tables. -/
noncomputable abbrev SignedCalendarAt.frozenPacketOperands :=
  cal.frozenPacketOperandsFor grid qpos position chart reader chargeFit (fun _ _ _ => 0)

end Diagonal

end BorderVNP
end Computability
end OAI

end
