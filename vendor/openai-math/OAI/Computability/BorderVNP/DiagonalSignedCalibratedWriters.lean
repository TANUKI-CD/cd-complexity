-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.DiagonalFrozenSignedTask
import OAI.Computability.BorderVNP.PackedRetainedSiteReportUse
import OAI.Computability.BorderVNP.PackedInheritedWorkOuter
import OAI.Computability.BorderVNP.PackedDeckEnergyRun
import OAI.Computability.BorderVNP.DiagonalCalendarTaskRoom
import OAI.Computability.BorderVNP.DiagonalSupportedReaderClock
import OAI.Computability.BorderVNP.PackedLocatedEmitterOperands
import OAI.Computability.BorderVNP.DiagonalHostReportRectangles
import OAI.Computability.BorderVNP.DiagonalReturnedVisitTail
import OAI.Computability.BorderVNP.DiagonalSignedDictionaryRoom
import OAI.Computability.BorderVNP.DiagonalSelectedPhaseWindows
import OAI.Computability.BorderVNP.DiagonalEmittedReportFrame
import OAI.Computability.BorderVNP.CubeRouteCalibratedPinned
import OAI.Computability.BorderVNP.CubeRouteCalibratedTable

set_option cleanup.letToHave false
set_option Elab.async true

-- OAI/Computability/BorderVNP/DiagonalFrozenReportBundleRoom.lean
section

/-! # Original signed seed bundles in the frozen report reservation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Cover Packing Packing.DeckGrid PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open Diagonal.ExternalSew Diagonal.CellEntries BorderVNP.Epoch
open TeamScales TeamContraction ParseBatch ParseBatchVerifier Prewire RoutingISA RoutingISA.SignedTaskArena
open DiagonalTallyAllocation DiagonalTallyCellReports VPVNP
open scoped Classical BigOperators BorderVNP.Epoch.Cube

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {sc : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} sc (E+1) dlog Q A B j)
    {k size R r t pins link inner depth J leaves copies : ℕ}
    {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner (k+1) Edge}
    {order : Fin (GridHosts.tileCount (Fintype.card (Epoch.Cube D)) depth) ≃ (Fin (Fintype.card (Epoch.Cube D)) → Deck (depth+2))}
    {state : ParseTable.State (Fin (k+1) × Bool) size}
    (W : WiredWitness G (Fin.last k) D (Fintype.card (Epoch.Cube D)) depth order state)
variable (position : (Fin (Fintype.card (Epoch.Cube D)) → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖≤1})
    (origin : Fin J ≃ Fin leaves × (Fin (Fintype.card (Epoch.Cube D)) → Deck (depth+2)))
    (code : PairedParameters k size ↪ ℕ) {ns ne np qe qa : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (channels : ((Fin (Fintype.card (Epoch.Cube D)) → Deck (depth+2)) × Direction (Fintype.card (Epoch.Cube D))) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount (Fintype.card (Epoch.Cube D)) depth) ↪ Fin qa)
    (slot base : Fin J → ℕ) (bank : Fin J → ℕ → Bool)
    (initial : TeamContraction.ProcessorSlots.StartupArena) (dir : Directory.Layout)
    (headerFactor profile ceiling outputs field : ℕ) (dirs : GeometryDirectories)
local_atom "source" => fun j : Fin J =>
  W.seedUseBundle position code sites edges ports channels groups (origin j).2 (slot j) (base j) copies (bank j)
local_atom "task" =>
  b.frozenSignedTask cube (k+1) k size headerFactor initial dir profile ceiling outputs field dirs

/-- The actual seed rows fit the three source-side reserves of the frozen task.
Every leaf contributes a full set of unary uses even when several originals share a destination. -/
theorem JointSchedule.frozenReportBundle_room
    (length : r=stretch b.ρ (k+1))
    (chart : CoverScale.initialDepth (Epoch.Cube D) r (k+1)=depth+1)
    (history : leaves=(epochCopies S)^epochs sc.τ (k+1))
    (teams : leaves*copies=b.physical.teamsPred (k+1)+1)
    {C : ℕ} (owner : Fin J → Fin C) :
    (∀ c : Fin C, supplementWords ((BundleDirectory.sourceRows owner c.val).map source) ≤ (task).p.report.supplementStride) ∧
    (∀ j, (source j).positions.length ≤ (task).p.report.marked) ∧
    (∑ j, (source j).useCount) = (task).p.report.uses := by
  let pars := pairedTableParameters (k+1) size
  have labelCount : Fintype.card (PairedParameters k size)=pars :=
    (Fintype.card_congr (ParseTable.numberedLabelEquiv (ParseTable.pairedNumbering (k+1)) k size)).trans (Fintype.card_fin _)
  have reports := b.frozenSignedTask_reports cube (k+1) k size headerFactor initial dir profile ceiling outputs field dirs
  have shape := reports.2.2.2.1
  have uses := reports.2.2.2.2.1
  rw [←length,chart,Nat.add_sub_cancel,←history,←seedPortCount (D:=D) depth] at shape
  rw [←length,←teams] at uses
  obtain ⟨count,marks,total⟩ := WiredWitness.physicalReportInventory (copies:=copies) (fun _ : Fin leaves => W)
    position origin code (fun _ => sites) (fun _ => edges) ports channels groups slot base bank
  rw [←count] at shape
  refine ⟨fun c => ?_,?_,?_⟩
  · rw [shape]
    apply report_supplement
    exact marks
  · rw [shape]
    exact marks
  · change (∑ j, (source j).useCount) = _ at total
    change (∑ j, (source j).useCount) = leaves*Fintype.card (PairedParameters k size)*Nat.clog 2 (r*(2*k+1)+1)*copies at total
    rw [total,labelCount,uses]
    dsimp only [pars]
    ring

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarReportInventory.lean
section

/-! # Original-bundle capacity of the deployed signed reader -/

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

open Packing.BottomReports DiagonalTallyCellReports

local_atom "trueTask" => cal.frozenTask grid qpos position chart reader chargeFit

/-- The installed calendar task and the chosen source report use the same
cube arena, included scalar ID deck, signed allocation and all 37 controls. -/
theorem SignedCalendarAt.frozenTask_eq_selected :
    let V := CoverScale.sites (Epoch.Cube D) (d₁+1)
    let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S (d₁+1) T₁)
    let arenaBase := GeometryAdvice.Allocation.stop ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁
      (located₁).outputs (w₁) (w₁)
    let arena := (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet scales.α (l+1))
      ((R₁+1)*exterior (ξ₁) (r₁) (l+1)) cells ((boundary S (d₁+1) T₁).edges+4*((R₁+1)*V))
      (dir₁).candidates (R₁+1) (r₁) (l+1) cap₁).selected cube.pred cube.b cube.h cube.copies cube.width
    let params := SignedTaskArena.physicalParameters arena (located₁).directories (l+1) ((fan S)^T₁*V)
      (seedSiteCapacity (l+1) (r₁) axes (d₁)) (pairedTableParameters (l+1) (size₁))
      (Nat.clog 2 ((r₁)*(2*l+1)+1))
      (Fintype.card (paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)) (w₁)
      (header*logWidth (r₁) (l+1)) (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁)
        (Fintype.card (Direction axes))))
    trueTask=SignedTaskArena.Layout.mk arena (cube.cubeID paid) params := by
  exact b.frozenSignedTask_eq_selected cube (size₁) header (initial₁) (dir₁) cap₁ ceiling₁ (located₁).outputs
    (w₁) (located₁).directories rfl rfl rfl grid.depth_eq rfl rfl rfl
      (Fintype.equivFin ((Epoch.Cube D) → Deck (EnrichedOuter.depth S (d₁+1) T₁+1)))

set_option maxHeartbeats 2000000 in
/-- The chosen site's actual task has room for the original report census at
each owner, each marked one-copy body, and the full expanded use sum. The
addresses and the transmitted use bits are the ones in the original roster. -/
theorem SignedCalendarAt.frozenReportInventory
    {bundles names countCases ce ca : ℕ}
    (original : Fin bundles ≃ Fin ((fan S)^T₁) × (Fin axes → Deck (d₁+2)))
    (code : PairedParameters l (size₁) ↪ ℕ)
    (siteID : (cal.frozenWitness.routedFine position).Site ↪ Fin names)
    (edgeID : (cal.frozenWitness.routedFine position).Edge ↪ Fin countCases)
    {np : ℕ} (portID : Fin (r₁) × Fin (publicWidth (tape₁)) ↪ Fin np)
    (channels : ((Fin axes → Deck (d₁+2)) × Direction axes) ↪ Fin ce)
    (groups : Fin tiles ↪ Fin ca) (slot base : Fin bundles → ℕ) (bank : Fin bundles → ℕ → Bool)
    {cells : ℕ} (owner : Fin bundles → Fin cells) :
    let source := fun i : Fin bundles => cal.frozenWitness.seedUseBundle position code siteID edgeID portID channels groups
      (original i).2 (slot i) (base i) (copies₁) (bank i)
    (∀ c : Fin cells, supplementWords ((Packing.BundleDirectory.sourceRows owner c.val).map source)≤(trueTask).p.report.supplementStride) ∧
    (∀ i,(source i).positions.length≤(trueTask).p.report.marked) ∧
    (∑ i,(source i).useCount)=(trueTask).p.report.uses := by
  exact b.frozenReportBundle_room cube cal.frozenWitness position original code siteID edgeID portID channels groups
    slot base bank (initial₁) (dir₁) header cap₁ ceiling₁ (located₁).outputs (w₁) (located₁).directories rfl
    grid.depth_eq.symm rfl grid.count owner

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarLocatedShape.lean
section

/-! # The two appended banks of the calendar gate table -/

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

/-- Sizes of the publication prefix and the two padded original-bundle banks for
the real table lowered on the calendar's preselected verifier. -/
theorem SignedCalendarAt.locatedGateTable_shape (initial : StartupArena) :
    let cells := CoverScale.sites (Cube D) (EnrichedOuter.depth S ((d₁)+1) T₁)
    let cables := (boundaryShape S ((d₁)+1) T₁).edges+4*(R₁+1)*tiles
    let depth := BottomReports.BundleSort.markedDepth cells J₁
    let t := cal.locatedGateTable grid qpos position initial
    ∃ pack, t.outputs = TerminalCells.signedGridOutputCount cables cells J₁ ((R₁+1)*tiles) 37 pack+
      (2^depth+2^depth) := by
  let plan := cal.seed.choose
  let wr := cal.seed.choose_spec.choose
  let fit := cal.seed.choose_spec.choose_spec
  have lit := (grid.template_directory (pins₁) (geo₁)).1
  have inputs := grid.packet_inputs φ q adv c charge factor coeff cal.output (tape₁) lit grid.link_eq.symm
    (order₁) position description
  exact plan.locatedFrozenTable_output_shape (tape₁) (order₁) position cal.frozenWitness cube b
    initial l (size₁) coeff wr hm fit.2.1 grid.count qpos grid.log_pos grid.word_eq
    grid.block_pos (grid.block_le.trans_eq grid.link_eq) grid.sites_pos inputs cal.output.1 φ q adv c charge factor
    rfl cal.output.2.1

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarFinishShape.lean
section

/-! # The actual sort widths and published directories of the calendar gate table -/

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
set_option maxHeartbeats 4800000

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

open CellPacketGeometry TerminalCells RoutingOutputs RoutingISA.SignedTaskArena
open GeometryAdviceRate

/-- The two sort depths that fix the native output arity also define the
physical directories stored in the same public gate table. The descriptor
sort reserves its spare receiving cell and its original chunk list. -/
theorem SignedCalendarAt.locatedGateTable_finishShape (initial : StartupArena) :
    let cells := CoverScale.sites (Cube D) (EnrichedOuter.depth S ((d₁)+1) T₁)
    let cables := (boundaryShape S ((d₁)+1) T₁).edges+4*(R₁+1)*tiles
    let live := (R₁+1)*tiles
    let marked := BottomReports.BundleSort.markedDepth cells J₁
    let t := cal.locatedGateTable grid qpos position initial
    let dest := Allocation.dest (initial.next+7*(dir₁).candidates) cap₁ ceiling₁ t.outputs w₁
    let ctl := controlsBase dest cables cells J₁ live
    let start := Retained.packetBase dest cables cells J₁ live 37
    ∃ wp wd chunks, t.outputs=signedGridOutputCount cables cells J₁ live 37 (Total wp wd)+(2^marked+2^marked) ∧
      t.directories=GeometryDirectories.published start wp wd (cells+1) chunks ctl (Total wp wd) marked ∧
      Total wp wd ≤ t.outputs := by
  intro cells cables live marked t dest ctl start
  refine ⟨_,_,_,rfl,rfl,?_⟩
  exact ((((Nat.le_add_left _ 37).trans (Nat.le_add_left ..)).trans (Nat.le_add_left ..)).trans
    (Nat.le_add_left ..)).trans (Nat.le_add_right ..)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarFinishSortShape.lean
section

/-! # The original concrete sort dimensions of the selected calendar table -/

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
set_option maxHeartbeats 4800000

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

open CellPacketGeometry TerminalCells RoutingOutputs RoutingISA.SignedTaskArena
open GeometryAdviceRate

open Packing.Inherited Packing.Inherited.FrozenTape CellPacketGeometry CellPacketGeometry.History
open CellPacketGeometry.LiveWords CellSparse.Packet TerminalCells
open Diagonal.CellEntries ParseBatchSort
local_atom "short₁" => 60*logWidth (r₁) (l+1)
local_atom "cells₁" => CoverScale.sites (Cube D) (EnrichedOuter.depth S (d₁+1) T₁)
local_atom "live₁" => (R₁+1)*tiles
local_atom "hooks₁" => Fintype.card (paid.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
local_atom "num₁" => fun z : paid.Entry => cube.scalarNumber paid (.inl z)
local_atom "fmt₁" => Boundary.seedFormat tape₁ order₁ position copies₁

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

/-- The public sort depth, descriptor sort depth and number of chunks
used by the terminal packet from this very seed tape. -/
noncomputable def SignedCalendarAt.frozenPacketSortShape : ℕ × ℕ × ℕ := by
  have lit := (grid.template_directory (pins₁) (geo₁)).1
  have inputs := grid.packet_inputs φ q adv c charge factor coeff cal.output (tape₁) lit grid.link_eq.symm
    (order₁) position description grid.sites_pos
  dsimp only at inputs
  rw [←Nat.mul_assoc 6 (R₁+1) tiles,←Nat.mul_assoc 4 (R₁+1) tiles] at inputs
  let tpl := tpl₁(inputs.2.2.2.2.choose,inputs.2.2.2.2.choose_spec.choose)
  exact (tpl.publicDepth,tpl.chunkDepth,tpl.chunkLabels.length)

/-- All admissible proofs of the schema tag bounds give exactly the
same two sort depths and original chunk count on the deployed template. -/
theorem SignedCalendarAt.frozenPacketSortShape_eq
    (hs : ∀ j, ((sources₁).tags j).length≤tagCap₁) (hf : ∀ j, ((last₁).tags j).length≤tagCap₁) :
    cal.frozenPacketSortShape grid position =
      ((tpl₁(hs,hf)).publicDepth,(tpl₁(hs,hf)).chunkDepth,(tpl₁(hs,hf)).chunkLabels.length) := rfl

/-- The original lowering uses the same concrete sort dimensions in its
output arity and its installed directory, down to the chunk and marker addresses. -/
theorem SignedCalendarAt.locatedGateTable_finishSortShape (initial : StartupArena) :
    let dims := cal.frozenPacketSortShape grid position
    let t := cal.locatedGateTable grid qpos position initial
    let dest := Allocation.dest (initial.next+7*(dir₁).candidates) cap₁ ceiling₁ t.outputs w₁
    let ctl := controlsBase dest cables₁ cells₁ J₁ live₁
    let start := Retained.packetBase dest cables₁ cells₁ J₁ live₁ 37
    t.outputs=signedGridOutputCount cables₁ cells₁ J₁ live₁ 37 (Total dims.1 dims.2.1)+(2^marked₁+2^marked₁) ∧
      t.directories=GeometryDirectories.published start dims.1 dims.2.1 (cells₁+1) dims.2.2 ctl
        (Total dims.1 dims.2.1) marked₁ ∧ Total dims.1 dims.2.1 ≤ t.outputs := by
  intro dims t dest ctl start
  refine ⟨rfl,rfl,?_⟩
  exact ((((Nat.le_add_left _ 37).trans (Nat.le_add_left ..)).trans (Nat.le_add_left ..)).trans
    (Nat.le_add_left ..)).trans (Nat.le_add_right ..)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarFrozenRouting.lean
section

/-! # The routed arena and original crossings of the calendar deployment -/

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

/-- The two-field routing directory of the signed program's frozen verifier. -/
noncomputable def SignedCalendarAt.frozenDirectory : Directory.Layout := dir₁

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
local_atom "X₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)

open Packing.RoutingOutputs

/-- The actual reserved gate table and its two appended banks occupy this
calendar reader's startup arena. Its route table, controls, destination
directory and private descriptions all fit before placement or pin data. -/
theorem SignedCalendarAt.locatedGateTable_routing
    (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1)) :
    let ar := (cal.frozenTask grid qpos position chart reader chargeFit).cube
    let dir := cal.frozenDirectory
    let t := located₁
    let base := Allocation.dest ((initial₁).next+7*dir.candidates) cap₁ (t.raw.reserve ceiling₁).size t.outputs (w₁)
    let ptr := bases base ar.cables ar.cells dir.entries
    SelectedRawWriterRoom ar dir (w₁) (X₁) (initial₁).next cap₁ (t.raw.reserve ceiling₁).size t.outputs (w₁) ∧
      RouteTableInputs ar dir scales.α (ξ₁) (l+1) (w₁) (initial₁).frame (ℓ₁) ∧
      controlsBase base ar.cables ar.cells dir.entries (dir.teams*dir.sites)+37≤ar.header.header ∧
      Directory.ISA.wordBound (Directory.ISA.placementBound dir ptr.privatePairs ptr.livePairs ar.cellStride)<2^(w₁) ∧
      dir.entries*dir.description≤dir.teams*dir.processors*(dir.literal/2) := by
  intro ar dir t base ptr
  let sy := _root_.OAI.Computability.BorderVNP.Cube.alphabet scales.α (l+1)
  let blk := _root_.OAI.Computability.BorderVNP.Cube.Physical.blocksFor ((R₁+1)*(X₁) : ℕ) (cube.h*cube.b) (sy^(cube.pred+1))
  let cap := _root_.OAI.Computability.BorderVNP.Cube.Physical.declarationCap cube.pred sy blk cube.b cube.h cube.width
  let dim := pairedTableParameters (l+1) (size₁) +
    Fintype.card (paid.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
  let length := JointHeader.PositiveFields.width cap₁ cube.pred sy cap (R₁+1) dim (b.physical.tally (l+1))
  let init : StartupArena := ⟨R₁+1,r₁,literal scales.α (l+1),b.physical.link (l+1),length,reader.packetBitCount⟩
  have initEq : initial₁ = init := by
    have arena := reader.frozenTask_startupArena (geo₁) (ℓ₁) (layout₁).header
    conv_rhs at arena => rw [(cal.frozenLayout_fields chart reader chargeFit).1,← grid.link_eq]
    exact arena
  have dirEq : dir=b.signedStartupDirectory (l+1) description :=
    (grid.template_directory (pins₁) (geo₁)).2
  have both := routing.table_at chart reader chargeFit header description ceiling₁ factor tiles J₁ t
    (initial₁) dir (ℓ₁) initEq dirEq grid.link_eq.symm
  have guard : SelectedRawWriterRoom ar dir (w₁) (X₁) (initial₁).next cap₁ (t.raw.reserve ceiling₁).size t.outputs (w₁) := both.1
  have literalEq : dir.literal = literal scales.α (l+1) := (grid.template_directory (pins₁) (geo₁)).1
  have short : dir.description≤dir.literal := by
    rw [literalEq]
    exact grid.geometricStorage.2.2.2.1.trans (Nat.div_le_self _ _)
  have tail : dir.entries*dir.description≤dir.teams*dir.processors*(dir.literal/2) := by
    rw [literalEq]
    change J₁*description≤(R₁+1)*(r₁)*(literal scales.α (l+1)/2)
    rw [← grid.count,Nat.mul_comm ((fan S)^T₁) copies₁]
    exact grid.geometricStorage.2.2.2.2
  obtain ⟨pack,shape⟩ := cal.locatedGateTable_shape grid qpos position (initial₁)
  let cells := CoverScale.sites (Cube D) (EnrichedOuter.depth S ((d₁)+1) T₁)
  let cables := (boundaryShape S ((d₁)+1) T₁).edges+4*(R₁+1)*tiles
  let depth := BottomReports.BundleSort.markedDepth cells J₁
  have cellEq : ar.cells=cells := by
    change CoverScale.sites (Cube D) (EnrichedOuter.depth S _ T₁) = _
    dsimp only [cells]
    rw [grid.depth_eq]
  have cableEq : ar.cables=cables := by
    change (boundary S _ T₁).edges+4*((R₁+1)*CoverScale.sites (Cube D) _)=_
    dsimp only [cables]
    rw [grid.depth_eq,grid.tiles_eq,Nat.mul_assoc]
    rfl
  have outs : t.outputs=PackedHistoryCircuit.TerminalCells.signedGridOutputCount ar.cables ar.cells
      dir.entries (dir.teams*dir.sites) 37 pack+(2^depth+2^depth) := by
    rw [cableEq,cellEq]
    exact shape
  exact ⟨guard,both.2,(guard.located_writer_fields pack depth outs short).1,
    (guard.located_writer_fields pack depth outs short).2,tail⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarHistoryWidth.lean
section

/-! # Exterior crossing widths on each original deployed history -/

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
    {schedule : PackedHistoryCircuit.Normalized.SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales schedule (cube.pred+1) extra}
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

local_atom "X₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)

open CellEntries Shortening Shortening.Adaptive Epoch.Round
attribute [local instance] portFintype

local_atom "P₁" => (withStartup (signedBody (cube.cubeID paid))).program
local_atom "free₁" => (cal.frozenSites grid qpos position chart reader chargeFit).enrichedFree
  (prog₁) (P₁) (l+1) (ec₁) (ℓ₁)
local_atom "seed" => cal.seed.choose
local_atom "nameSite" => (Fintype.equivFin (cal.frozenWitness.routedFine position).Site).toEmbedding
local_atom "nameEdge" => (Fintype.equivFin (cal.frozenWitness.routedFine position).Edge).toEmbedding
local_atom "namePort" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local_atom "tag" => ParseTable.signedLiteralCode (s:=size₁) ord

/-- On each original packed term, count actual crossings after installing the frozen
site's literals. The very same numbered cell assignment fits the label-index scanner
in the task selected before the term. -/
theorem SignedCalendarAt.frozenSites_history_width
    (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1))
    (table : (seedBundle (tape₁) axes (d₁) (order₁) position copies₁).Tables F) :
    let dir := cal.frozenDirectory
    let ar := (cal.frozenTask grid qpos position chart reader chargeFit).cube
    let x := fun _ : Unit => false
    let bottom := (seed).frozenLeaf (tape₁) (order₁) position cal.frozenWitness tag nameSite nameEdge namePort table x
    let M := (seed).compiled.machine
    ∀ h : (packHistory bottom M.epoch T₁).Index,
    let N := EnrichedTape.network (e:=paid) (S:=schedule) (pins:=pins₁) (prog₁) (geo₁).fits position free₁ grid.count M bottom rfl h
    let st := ((packHistory bottom M.epoch T₁).term h).val
    let number := Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth (e:=paid) schedule ((d₁)+1) T₁+1))
    let cell := fun v : N.Site => number (reduceMove (EnrichedOuter.depth (e:=paid) schedule ((d₁)+1) T₁) (st.route.origin v))
    intercellWidth N cell ≤ 2*(R₁+1)*(X₁) ∧
      _root_.OAI.Computability.BorderVNP.Cube.LabelIndex.wordEnvelope ar.alphabet
        (intercellWidth N cell+dir.teams*((dir.fields+1)*(dir.processors*dir.literal))) < 2^(w₁) := by
  classical
  intro dir ar x bottom M h N st number cell
  have widths : (seed).SewnWidths grid.count (ℓ₁) (X₁) (1/2) :=
    (congrArg (fun link => (seed).SewnWidths grid.count link (X₁) (1/2)) grid.link_eq).mp
      (routing.sewn header Q (seed)).choose_spec
  have sparse := (seed).frozen_signed_intercell_width (prog₁) (geo₁).fits cal.frozenWitness position tag
    nameSite nameEdge namePort table x (free₁) grid.count widths h number
  have guard := (cal.locatedGateTable_routing grid qpos position chart reader chargeFit routing).1
  exact ⟨sparse.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide : 0<2))),
    (seed).frozen_signed_label_envelope (prog₁) (geo₁).fits cal.frozenWitness position tag nameSite nameEdge
      namePort table x (free₁) grid.count widths h number guard rfl⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarFeasiblePost.lean
section

/-! # The scanner address and finish budgets of the installed calendar task -/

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
set_option maxHeartbeats 4300000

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

local_atom "par₁" => pairedTableParameters (l+1) (size₁)
local_atom "cubeEntries" => _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local_atom "gadgets" => Fintype.card (paid.Entry ⊕ cubeEntries)
local_atom "query₁" => Fintype.card (Board.Physical (par₁) (budget₁+6) w₁ (paid.Entry ⊕ cubeEntries))
local_atom "guess₁" => Fintype.card (Guess (Fin (par₁)) reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))


open CellPacketGeometry TerminalCells RoutingOutputs RoutingISA.SignedTaskArena
open TeamContraction.JointHeader RoutingISA.Evaluator.ScheduleClock
local_atom "symbols₁" => BorderVNP.Cube.alphabet scales.α (l+1)
local_atom "traffic₁" => (((R₁+1)*exterior (ξ₁) (r₁) (l+1)) : ℕ)
local_atom "headerCap₁" => BorderVNP.Cube.Physical.declarationCap cube.pred symbols₁
  (BorderVNP.Cube.Physical.blocksFor traffic₁ (cube.h*cube.b) (symbols₁^(cube.pred+1))) cube.b cube.h cube.width
local_atom "cells₁" => CoverScale.sites (Cube D) (EnrichedOuter.depth S ((d₁)+1) T₁)
local_atom "cables₁" => (boundaryShape S ((d₁)+1) T₁).edges+4*(R₁+1)*tiles
local_atom "live₁" => (R₁+1)*tiles
local_atom "dest₁" => Allocation.dest ((initial₁).next+7*(dir₁).candidates)
  cap₁ ceiling₁ (located₁).outputs w₁
local_atom "ctl₁" => controlsBase dest₁ cables₁ cells₁ J₁ live₁
local_atom "start₁" => Retained.packetBase dest₁ cables₁ cells₁ J₁ live₁ 37
local_atom "digits₁" => Nat.clog 2 (r₁*(2*l+1)+1)
local_atom "marked₁" => BottomReports.BundleSort.markedDepth cells₁ J₁
local_atom "public₁" => ⌈publicWork (cube.pred+1) scales.α (r₁) (l+1) (R₁+1)⌉₊
local_atom "local₁" => ⌈localWork (cube.pred+1) (E+2) scales.α (ξ₁) (r₁) (l+1) (R₁+1)⌉₊

private theorem placed_ranges (task : SignedTaskArena.Layout) (a : StartupArena)
    (candidates reserve gates originals live p d depth chunks field w outputs : ℕ)
    (shape : outputs=signedGridOutputCount task.cube.cables task.cube.cells originals live 37 (Total p d)+(2^depth+2^depth)) :
    let fresh := a.next+7*candidates
    let dest := Allocation.dest fresh reserve gates outputs field
    let ctl := controlsBase dest task.cube.cables task.cube.cells originals live
    let start := Retained.packetBase dest task.cube.cables task.cube.cells originals live 37
    let dirs := GeometryDirectories.published start p d (task.cube.cells+1) chunks ctl (Total p d) depth
    task.cube.header.header=Allocation.stop fresh reserve gates outputs field w →
    task.p.sorted=dirs.sorted → task.p.padded=dirs.padded → task.cube.cells≤task.p.report.cells →
    task.SparsePlacement a.frame ctl ∧ task.p.sorted+task.p.padded≤task.cube.header.packetBase ∧
      ctl+37≤task.cube.header.packetBase ∧ a.next≤ctl ∧ a.next≤task.p.sorted := by
  subst outputs
  intro fresh dest ctl start dirs base sorted padded cells
  obtain ⟨location,safe,space⟩ := Retained.signed_finish_directories task a candidates reserve gates originals
    live p d depth field w chunks base sorted padded cells
  have startBelow : a.next+7*candidates≤dest := by dsimp only [dest,fresh,Allocation.dest,Allocation.temp]; omega
  have ctlAbove : a.next≤ctl := ((Nat.le_add_right ..).trans startBelow).trans (by dsimp only [ctl,controlsBase,bases]; omega)
  have sortedAbove : ctl≤task.p.sorted := by
    rw [sorted]
    change ctl≤(ctl+37)+(2^p+2^p)
    exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  exact ⟨location,safe,space,ctlAbove,ctlAbove.trans sortedAbove⟩

/-- The physical calendar's own sort arrays, pinned reader and declared cube
share these finish bounds at the chosen length. The two batch inequalities
were measured before the field chart or execution was selected. -/
theorem SignedCalendarAt.frozenDeployedFeasiblePostOfShape
    (rates : CalendarPostRateAt cube b φ q adv c charge (l+1))
    {wp wd chunks : ℕ}
    (arity : (located₁).outputs=signedGridOutputCount cables₁ cells₁ J₁ live₁ 37 (Total wp wd)+(2^marked₁+2^marked₁))
    (directories : (located₁).directories=GeometryDirectories.published start₁ wp wd (cells₁+1) chunks
      ctl₁ (Total wp wd) marked₁) (total : Total wp wd ≤ (located₁).outputs) :
    let task := cal.frozenTask grid qpos position chart reader chargeFit
    task.DeployedFeasiblePost initial₁ dir₁ ctl₁ cap₁ cube.pred symbols₁ headerCap₁ w₁ query₁ guess₁ reader.gates
      pins₁ r₁ wp wd digits₁ (exterior ξ₁ r₁ (l+1)) public₁ local₁ reader.charge (R₁+1) par₁ gadgets := by
  intro task
  have nc : task.cube.cells=cells₁ := by
    change CoverScale.sites (Cube D) (EnrichedOuter.depth S _ T₁)=_
    rw [grid.depth_eq]
  have ne : task.cube.cables=cables₁ := by
    change (boundary S _ T₁).edges+4*((R₁+1)*CoverScale.sites (Cube D) _)=_
    rw [grid.depth_eq,grid.tiles_eq,Nat.mul_assoc]
    rfl
  have geometry := placed_ranges task initial₁ (dir₁).candidates cap₁ ceiling₁ J₁ live₁ wp wd marked₁ chunks
    w₁ w₁ (located₁).outputs (by rw [ne,nc]; exact arity)
  dsimp only at geometry
  rw [ne,nc] at geometry
  have sorted : task.p.sorted=(located₁).directories.sorted := rfl
  have padded : task.p.padded=(located₁).directories.padded := rfl
  obtain ⟨place,sortBound,ctlBound,above,protectedSort⟩ := geometry rfl
    (sorted.trans (congrArg GeometryDirectories.sorted directories))
    (padded.trans (congrArg GeometryDirectories.padded directories)) (nc ▸ (le_rfl : task.cube.cells≤task.p.report.cells))
  have saved := cal.frozenTask_room grid qpos position chart reader chargeFit
  have endFit : task.endAddress w₁ query₁ guess₁ reader.gates<2^w₁ := saved.2.1
  have fits := task.finish_word_room endFit
  have hdr : (initial₁).header=PositiveFields.width cap₁ cube.pred symbols₁ headerCap₁ task.cube.teams task.dim w₁ :=
    (cal.frozenLayout_fields chart reader chargeFit).1
  have addrFit : task.FinishAddresses initial₁ ctl₁ cap₁ cube.pred symbols₁ headerCap₁ w₁ w₁ query₁ guess₁ reader.gates :=
    ⟨endFit,saved.2.2.1,hdr,le_rfl,fits.1,fits.2.1,fits.2.2.1,place,sortBound,ctlBound,rfl,rfl,rfl,
      fun z => (Fintype.equivFin (paid.Entry ⊕ cubeEntries) (.inr z)).isLt,above,protectedSort⟩
  obtain ⟨slots,rectangle⟩ := rates l rfl chart reader chargeFit
  have ξsmall : (ξ₁) ≤ 1 := by linarith [scales.tau_small,scales.alpha_small]
  have budgets := post_window_capacities (a:=cube.pred+1) (D:=E+2) (α:=scales.α) (ξ:=ξ₁)
    (Nat.succ_pos l) (stretch_one b.ρ (l+1)) (Nat.succ_pos (R₁)) ξsmall addrFit.wordPos addrFit.wordPos
    total (located₁).packet_bound slots
  have copied : reader.packetBitCount≤r₁ := (cal.frozenBootBounds grid qpos position chart reader chargeFit).2.1
  have count : reader.packetBitCount=w₁*(6+3*reader.gates+query₁+81)+pins₁ := rfl
  have arena := reader.frozenTask_startupArena geo₁ ℓ₁ (layout₁).header
  have literalPositive : 1≤literal scales.α (l+1) := Nat.le_floor (by
    simpa using Real.one_le_rpow (by exact_mod_cast Nat.succ_pos l : 1≤((l+1:ℕ):ℝ))
      (show 0≤1-(scales.α:ℝ)/3 by linarith [scales.alpha_small]))
  refine ⟨addrFit,⟨slots,rectangle,budgets.1,budgets.2.1,budgets.2.2⟩,rfl,rfl,rfl,rfl,cube.block_pos,
    Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by positivity) _),?_,?_,?_,saved.2.2.2.2.1⟩
  · intro pp lp
    exact Nat.add_le_add_right ((dir₁).directory_length_le pp lp) _
  · change (6+3*reader.gates+query₁)*w₁ ≤ reader.packetBitCount
    rw [count,Nat.mul_comm (6+3*reader.gates+query₁)]
    exact (Nat.mul_le_mul_left _ (Nat.le_add_right _ 81)).trans (Nat.le_add_right _ _)
  · have extent : (initial₁).count = r₁*literal scales.α (l+1) := congrArg StartupArena.count arena
    exact (((Nat.le_add_left ..).trans (count ▸ copied)).trans (Nat.le_mul_of_pos_right _ literalPositive)).trans_eq extent.symm

/-- On the deployed calendar the calibrated finish uses the actual private
scanner, the two installed sort depths and the common pin banks. -/
theorem SignedCalendarAt.frozenDeployedFeasiblePost (rates : CalendarPostRateAt cube b φ q adv c charge (l+1)) :
    let dims := cal.frozenPacketSortShape grid position
    let task := cal.frozenTask grid qpos position chart reader chargeFit
    task.DeployedFeasiblePost initial₁ dir₁ ctl₁ cap₁ cube.pred symbols₁ headerCap₁ w₁ query₁ guess₁ reader.gates
      pins₁ r₁ dims.1 dims.2.1 digits₁ (exterior ξ₁ r₁ (l+1)) public₁ local₁ reader.charge (R₁+1) par₁ gadgets := by
  intro dims task
  obtain ⟨arity,placed,total⟩ := cal.locatedGateTable_finishSortShape grid qpos position initial₁
  exact cal.frozenDeployedFeasiblePostOfShape grid qpos position chart reader chargeFit rates arity placed total

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarWriterFinishWindows.lean
section

/-! # Finish windows at the dimensions read by the physical writer -/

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
set_option maxHeartbeats 4300000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

local_atom "r₁" => stretch b.ρ (l+1)
local_atom "w₁" => b.physical.word (l+1)
local_atom "R₁" => b.physical.teamsPred (l+1)
local_atom "ξ₁" => (scales.τ : ℝ)/5

variable (grid : LocatedSignedGridAt cube b header (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)


open RoutingISA.Evaluator.ScheduleClock

/-- The native writer uses the deployed sort depths and power digits, with
its public and local work computed from the cube stored in the task. -/
theorem SignedCalendarAt.frozenWriterFinishWindows
    (rate : CalendarPostRateAt cube b φ q adv c charge (l+1)) :
    let task := cal.frozenTask grid qpos position chart reader chargeFit
    let dims := cal.frozenPacketSortShape grid position
    task.FinishWindows r₁ w₁ dims.1 dims.2.1 (Nat.clog 2 (r₁*(2*l+1)+1)) (exterior ξ₁ r₁ (l+1))
      ⌈publicWork (task.cube.n+1) scales.α r₁ (l+1) (R₁+1)⌉₊
      ⌈localWork (task.cube.n+1) (E+2) scales.α ξ₁ r₁ (l+1) (R₁+1)⌉₊ reader.charge := by
  intro task dims
  have axis : task.cube.n = cube.pred := rfl
  rw [axis]
  exact (cal.frozenDeployedFeasiblePost grid qpos position chart reader chargeFit rate).windows

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarArgumentBudget.lean
section

/-! # The chosen argument budget at the actual number of calendar teams -/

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
local_atom "W₁" => cal.frozenWitness
local_atom "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local_atom "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local_atom "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local_atom "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local_atom "x₁" => fun _ : Unit => false

local_atom "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local_atom "selectedSites" => cal.frozenSites grid qpos position chart reader chargeFit
local_atom "table₁" => (located₁).raw.reserve ceiling₁
local_atom "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local_atom "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local_atom "fresh₁" => (initial₁).next+7*(directory₁).candidates
local_atom "P₁" => (signedProgram (cube.cubeID paid)).program
local_atom "free₁" => (selectedSites).enrichedFree prog₁ P₁ (l+1) ec₁ ℓ₁
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit

local_atom "hold₁" => cal.frozenRouteBlock chart reader chargeFit
local_atom "boots₁" => cal.frozenSites_boots grid qpos position chart reader chargeFit hold₁
local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local_atom "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local_atom "qdim" => pairedTableParameters (l+1) size₁+Fintype.card identifiers
local notation3 (prettyPrint := false) "fullPin" h => (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode h

open RoutingISA.Evaluator.ScheduleClock TeamContraction.JointHeader
local_atom "wired₁" => CellEntries.SewnTape.wiring (regs:=64) (w:=w₁) (ec:=ec₁)
  (width:=w₁+1) prog₁ (geo₁).fits free₁ pins₁
local_atom "params₁" => pairedTableParameters (l+1) (size₁)
local_atom "scalars₁" => Fintype.card (paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
local_atom "public₁" => ⌈publicWork (cube.pred+1) scales.α (r₁) (l+1) (R₁+1)⌉₊
local_atom "local₁" => ⌈localWork (cube.pred+1) (E+2) scales.α (ξ₁) (r₁) (l+1) (R₁+1)⌉₊
local_atom "route₁" => 512*(cube.pred+1+BorderVNP.Cube.Tally.selectorWidth cube.pred cube.copies cube.h+1)
local_atom "fixed₁" => (CubeConstants.install (cube.cubeID paid)).slots
local_atom "argWidth" => BorderVNP.Cube.Tally.argumentWidth cube.pred cube.b cube.h cube.copies cube.width
local_atom "finish₁" => ScheduleClock.cubeCoefficient cube.pred cube.b cube.h cube.copies cube.width argWidth
local_atom "read₁" => BorderVNP.Cube.TeamRowClock.physicalCoefficient cube.pred cube.b cube.h cube.copies cube.width

local_atom "readerInputs" => Fintype.card (Board.Physical params₁ (budget₁+6) w₁ identifiers)
local_atom "selectedCost" => uniformWindows r₁ (R₁+1) outside₁ public₁ local₁ route₁ fixed₁ finish₁ read₁


/-- The selected argument window uses the same native team count and width as
the funded window on the original calendar. -/
theorem JointSchedule.normalizedArgumentBudget :
    (scales.chosenSignedWindows cube E (l+1) r₁).argumentsCalls=(selectedCost).argumentsCalls := by
  unfold EpochScales.chosenSignedWindows EpochScales.signedWindows
  rw [(b.sizes (Nat.succ_pos l)).1]

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarIssuedFinishAddresses.lean
section

/-! # Reader finish addresses on the actual issued report control rectangle -/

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
set_option maxHeartbeats 4300000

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

local_atom "par₁" => pairedTableParameters (l+1) (size₁)
local_atom "cubeEntries" => _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local_atom "gadgets" => Fintype.card (paid.Entry ⊕ cubeEntries)
local_atom "query₁" => Fintype.card (Board.Physical (par₁) (budget₁+6) w₁ (paid.Entry ⊕ cubeEntries))
local_atom "guess₁" => Fintype.card (Guess (Fin (par₁)) reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))


open CellPacketGeometry TerminalCells RoutingOutputs RoutingISA.SignedTaskArena
open TeamContraction.JointHeader RoutingISA.Evaluator.ScheduleClock
local_atom "symbols₁" => BorderVNP.Cube.alphabet scales.α (l+1)
local_atom "traffic₁" => (((R₁+1)*exterior (ξ₁) (r₁) (l+1)) : ℕ)
local_atom "headerCap₁" => BorderVNP.Cube.Physical.declarationCap cube.pred symbols₁
  (BorderVNP.Cube.Physical.blocksFor traffic₁ (cube.h*cube.b) (symbols₁^(cube.pred+1))) cube.b cube.h cube.width
local_atom "cells₁" => CoverScale.sites (Cube D) (EnrichedOuter.depth S ((d₁)+1) T₁)
local_atom "cables₁" => (boundaryShape S ((d₁)+1) T₁).edges+4*(R₁+1)*tiles
local_atom "live₁" => (R₁+1)*tiles
local_atom "dest₁" => Allocation.dest ((initial₁).next+7*(dir₁).candidates)
  cap₁ ceiling₁ (located₁).outputs w₁
local_atom "ctl₁" => controlsBase dest₁ cables₁ cells₁ J₁ live₁
local_atom "start₁" => Retained.packetBase dest₁ cables₁ cells₁ J₁ live₁ 37
local_atom "digits₁" => Nat.clog 2 (r₁*(2*l+1)+1)
local_atom "public₁" => ⌈publicWork (cube.pred+1) scales.α (r₁) (l+1) (R₁+1)⌉₊
local_atom "local₁" => ⌈localWork (cube.pred+1) (E+2) scales.α (ξ₁) (r₁) (l+1) (R₁+1)⌉₊

local_atom "issued" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local_atom "actualTask" => cal.frozenTask grid qpos position chart reader chargeFit
local_atom "actualOrigin" => Allocation.dest ((initial₁).next+7*(issued).candidates)
  cap₁ ((located₁).raw.reserve ceiling₁).size (located₁).outputs w₁

set_option cleanup.letToHave false in
/-- The observed header dimensions and the actual source directory point at
the same reader and sparse-call placement after the last registered report. -/
theorem SignedCalendarAt.frozenIssuedFinishAddresses (rates : CalendarPostRateAt cube b φ q adv c charge (l+1)) :
    let task := actualTask
    let ctl := controlsBase actualOrigin task.cube.cables task.cube.cells (issued).entries ((issued).teams*(issued).sites)
    task.FinishAddresses initial₁ ctl task.cube.header.profile task.cube.n task.cube.header.d task.cube.header.cap
      w₁ w₁ query₁ guess₁ reader.gates := by
  intro task ctl
  have nc : task.cube.cells=cells₁ := by
    change (actualTask).cube.cells=_
    rw [cal.frozenTask_eq_selected grid qpos position chart reader chargeFit]
    rfl
  have ne : task.cube.cables=cables₁ := by
    change (actualTask).cube.cables=_
    rw [cal.frozenTask_eq_selected grid qpos position chart reader chargeFit]
    change (boundary S (d₁+1) T₁).edges+4*((R₁+1)*CoverScale.sites (Cube D) (d₁+1))=_
    rw [grid.tiles_eq,Nat.mul_assoc]
    rfl
  have origin := (cal.frozenIssuedPlacement grid qpos position chart reader chargeFit).2.2.1
  have same : ctl=ctl₁ := by
    dsimp only [ctl]
    rw [origin,nc,ne]
    rfl
  have dims : task.cube.header.profile=cap₁ ∧ task.cube.n=cube.pred ∧ task.cube.header.d=symbols₁ ∧
      task.cube.header.cap=headerCap₁ := by
    change (actualTask).cube.header.profile=cap₁ ∧ (actualTask).cube.n=cube.pred ∧
      (actualTask).cube.header.d=symbols₁ ∧ (actualTask).cube.header.cap=headerCap₁
    rw [cal.frozenTask_eq_selected grid qpos position chart reader chargeFit]
    exact ⟨rfl,rfl,rfl,rfl⟩
  rw [same,dims.1,dims.2.1,dims.2.2.1,dims.2.2.2]
  exact (cal.frozenDeployedFeasiblePost grid qpos position chart reader chargeFit rates).addresses

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSignedCalibratedWriters.lean
section

/-! # Calibrating the signed shared wire at the actual published guard inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open BorderVNP.Cube BorderVNP.Cube.Physical Tally LocalRow CubeHeaderInstall JointHeader PackedHistoryCircuit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {header : ℕ}
variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {frame : ℕ}
variable {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
variable {startReg endReg : Fin (R+1) → Bank w} {initial final : Fin (R+1) → Memory w}
variable {log : Fin (R+1) → List (TeamRAM.Event w)} {dst ib hb sb : Fin (R+1) → ℕ}
variable {guess : Fin (R+1) → ℕ → Bool}

local_atom "entries" => List.length (D.directory pp lp)
local_atom "tab" => ar.table frame (List.length (D.directory pp lp)+ar.header.d.choose 2)
local_atom "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local_atom "PF" => fun u => G.processorFields u pin ext (ib u) (hb u) (sb u)
local_atom "BF" => fun u => G.transferFrame u header (dst u)

set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

/-- The genuine signed raw-input certificate and selected route scale yield the
per-exterior layout required by the signed preparation frame. In particular its
link-capacity bounds are computed from the actual returned label memory of team zero. -/
theorem signed_calibrated_writer_layout {α ξ : ℝ} {scale : ℕ} (fit : Diagonal.RouteTableInputs ar D α ξ scale w frame link)
    (H : ∀ u, WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) (pub u) (mac u) (startReg u) (initial u)
      (log u) (endReg u) (final u))
    (base : ∀ u,(pub u 0).val=frame)
    (pointers : ∀ u,TablePointers tab (readings (initial u)))
    (sources : ∀ u,ProfileRouteInputs ((PF) u) ((BF) u) (pub u) (guess u) (initial u))
    (inputRoom : ∀ u,((PF) u).header.length≤frame)
    (subRoom : ∀ u,frame+13 < ib u ∧ ib u+((PL) u).count ≤ ar.header.header)
    (frameFit : ∀ u, ((BF) u).Fits w (pub u 0).val)
    {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (id : I ↪ ℕ) (widths : I → ℕ)
    (slotted : Memory w) (dest : ℕ) (P : SlottedWriter ar D pp lp ((PL) 0) (pub 0) slotted dest cell id widths)
    (published : initial 0 = Packing.Directory.ISA.publish slotted (pub 0 0).val dest (D.directory pp lp))
    (processors : D.processors=r) (literal : D.literal=G.program.length+t) (sourceTeams : D.teams=R+1)
    (literalRoom : D.literal ≤ TeamScales.literal α scale) (headerRoom : (header:ℝ) ≤ r*(scale:ℝ)^(24/25:ℝ))
    (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ) (profile : List Bool)
    (claims : List (List Bool)) (pad : ℕ) (word : Broadcast ar.n ar.header.d ar.header.cap)
    (room : SignedPrep.PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub 0) (slotted:=slotted)
      (base:=dest) ((BF) 0) old fresh gates outputs bitWidth off ell controls profile claims pad word R (TeamScales.exterior ξ r scale))
    (valid : declarationInRange word) (selected : Memory w) {es reg}
    (label : Runs (pub 0) (mac 0) (.seq LabelIndex.directoryProgram NativeIntervals.prepare) (startReg 0) (initial 0) es reg selected) :
    let axis := Fin.ofNat (ar.n+1) (readCode (ar.n+1) word.1)
    let decl : LengthDeclaration ar.n ar.header.d := ⟨axis,fun p j => readCode (ar.header.cap+1) (word.2 p j)⟩
    let input := powerHeaderImage ar ((BF) 0).dst (readings selected)
    let wl := weightLayout ar frame axis.val
    let group := fun j : Fin ar.header.d => TeamNative.owner R (wl.weight input) j.val
    let owner := ar.receivingOwner frame axis R input
    let g := ar.sharedRows frame axis.val entries
    let row := RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h decl group
    (∀ u,ReturnedWriters ar D pp lp owner decl group ((PL) u) (H u)) →
    ∃ L : WireLayout (R+1) r link,L.header=header ∧ L.width=tableWidth tab row room.teamArena.symm ∧
      SharedRoutePrepared G pin ext L D pp lp owner ar.cellBank ar.cellStride tab row pub final dst ib hb sb guess ∧
      ∀ u, g.Emitted (readings (H u).sharedInput) (readings (final u)) ∧ g.Fits w (readings (H u).sharedInput) ∧
        SymbolFrame g (readings (H u).sharedInput) ar.header.blocks ar.K ar.h decl group := by
  intro axis decl input wl group owner g row done
  apply pinned_sharedRoutePrepared fit.links H room.teamArena.symm fit.teams (fit.tables pp lp).1 fit.ceiling
    fit.frameBefore base pointers sources inputRoom subRoom frameFit cell id widths slotted dest P published
    processors literal sourceTeams room.processors room.fields room.payload literalRoom fit.teamBound headerRoom
    fit.physicalLink old fresh gates outputs bitWidth off ell profile claims pad word selected label
  · rw [published]; exact room.boot
  · exact room.geometry
  · exact room.copied
  · exact Nat.zero_lt_of_lt room.alphabet
  · exact room.blocks
  · exact room.bank
  · rw [published,←base 0]; exact room.labels
  · rw [published,←base 0]; exact room.cells
  · exact room.budget
  · exact room.million
  · exact room.scaled
  · exact valid
  · exact room.rawSpace
  · exact done

end TeamContraction

end BorderVNP
end Computability
end OAI

end
