-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.DiagonalCalendarTaskRoom
import OAI.Computability.BorderVNP.DiagonalCalendarPlannerTask
import OAI.Computability.BorderVNP.DiagonalSignedCalibratedWriters
import OAI.Computability.BorderVNP.DiagonalSignedSharedCandidate
import OAI.Computability.BorderVNP.DiagonalIssuedSourceGeometry
import OAI.Computability.BorderVNP.DiagonalCalendarSourceCellMarks
import OAI.Computability.BorderVNP.DiagonalCalendarMeanPairCapacity
import OAI.Computability.BorderVNP.DiagonalCalendarArgumentScalars
import OAI.Computability.BorderVNP.DiagonalChargedPostProjection

set_option cleanup.letToHave false
set_option Elab.async true

-- OAI/Computability/BorderVNP/DiagonalCalendarWriterPostShape.lean
section

/-! # Header and control coordinates of the calendar’s physical post request -/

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

set_option maxRecDepth 11000
set_option maxHeartbeats 4300000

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
open RoutingOutputs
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
local_atom "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local_atom "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local_atom "physicalDest" => Allocation.dest ((initial₁).next+7*(directory₁).candidates)
  cap₁ ((located₁).raw.reserve ceiling₁).size (located₁).outputs w₁
local_atom "physicalCtl" => controlsBase physicalDest
  (selectedTask).cube.cables (selectedTask).cube.cells (directory₁).entries ((directory₁).teams*(directory₁).sites)

/-- The directory and controls of the booted writer agree with the geometric finish
layout. The same selected cube supplies the axis count and declaration capacity. -/
theorem SignedCalendarAt.frozenWriterPostShape :
    directory₁=dir₁ ∧ physicalCtl=ctl₁ ∧ headerCap₁=(selectedTask).cube.header.cap ∧ (selectedTask).cube.n=cube.pred := by
  let task := selectedTask
  have dirEq : directory₁=dir₁ := (cal.frozenSourceRoom grid qpos position chart reader chargeFit).1
  have cells : task.cube.cells=cells₁ :=
    (congrArg (fun t : SignedTaskArena.Layout => t.cube.cells) (cal.frozenEarlyTask grid qpos position chart reader chargeFit)).symm
  have cables : task.cube.cables=cables₁ :=
    (congrArg (fun t : SignedTaskArena.Layout => t.cube.cables) (cal.frozenEarlyTask grid qpos position chart reader chargeFit)).symm
  refine ⟨dirEq,?_,rfl,rfl⟩
  change controlsBase physicalDest task.cube.cables task.cube.cells (directory₁).entries ((directory₁).teams*(directory₁).sites)=_
  rw [dirEq,cables,cells,(located₁).raw.reserve_size ceiling₁ (located₁).raw_bound]
  rfl

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarWriterFeasible.lean
section

/-! # Feasibility of the deployed writer request -/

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
local_atom "budget₁" => adv (adviceScale b.σ b.ρ (l+1))
local_atom "pins₁" => (pairedTableParameters (l+1) (size₁)+2)*(budget₁+6)
local_atom "d₁" => CoverScale.initialDepth (Cube D) (r₁) (l+1)-1
local_atom "axes" => Fintype.card (Cube D)
local_atom "tiles" => GridHosts.tileCount axes (d₁)
local_atom "prog₁" => cube.signedSiteProgram paid
local_atom "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)

variable (grid : LocatedSignedGridAt cube b header (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local_atom "T₁" => epochs scales.τ (l+1)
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

local_atom "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local_atom "table₁" => (located₁).raw.reserve ceiling₁
local_atom "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local_atom "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local_atom "fresh₁" => (initial₁).next+7*(directory₁).candidates
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit

local_atom "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width

open RoutingISA.Evaluator.ScheduleClock TeamContraction.JointHeader
local_atom "params₁" => pairedTableParameters (l+1) (size₁)
local_atom "scalars₁" => Fintype.card (paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)

local_atom "readerInputs" => Fintype.card (Board.Physical params₁ (budget₁+6) w₁ identifiers)

local_atom "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local_atom "ctl₁" => RoutingOutputs.controlsBase origin₁
  (selectedTask).cube.cables (selectedTask).cube.cells (directory₁).entries ((directory₁).teams*(directory₁).sites)
local_atom "guesses₁" => Fintype.card (Guess (Fin params₁) reader.gridRank
  (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))



open TeamContraction.JointHeader

private theorem actualFeasibility {task : SignedTaskArena.Layout} {a : StartupArena}
    {d physical : Packing.Directory.Layout}
    {ctl active reserve axisCount groups cap actualCap w query guesses gates indices r wp wd digits limit
      publicCost localCost actualPublic actualLocal ticks teams parameters scalars : ℕ}
    (prior : task.DeployedFeasiblePost a d ctl reserve axisCount groups cap w query guesses gates indices
      r wp wd digits limit publicCost localCost ticks teams parameters scalars)
    (directory : physical=d) (control : active=ctl) (capacity : cap=actualCap)
    (window : task.FinishWindows r w wp wd digits limit actualPublic actualLocal ticks) :
    task.DeployedFeasiblePost a physical active reserve axisCount groups actualCap w query guesses gates indices
      r wp wd digits limit actualPublic actualLocal ticks teams parameters scalars := by
  cases directory
  cases control
  cases capacity
  exact ⟨prior.addresses,window,prior.teamCount,prior.dimension,prior.parametersAt,prior.scalarsAt,
    prior.positive,prior.alphabet,prior.directories,prior.readerCopied,prior.readerIndices,prior.frameRoom⟩

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 16000 in
/-- The concrete writer's directory, physical control word and task width
satisfy every post-call requirement at the chosen calendar rate. -/
theorem SignedCalendarAt.frozenWriterFeasible
    (rate : CalendarPostRateAt cube b φ q adv c charge (l+1)) :
    let task := selectedTask
    let sorts := cal.frozenPacketSortShape grid position
    task.DeployedFeasiblePost initial₁ directory₁ ctl₁ cap₁ cube.pred (BorderVNP.Cube.alphabet scales.α (l+1))
        task.cube.header.cap w₁ readerInputs guesses₁ reader.gates pins₁ r₁ sorts.1 sorts.2.1
        (Nat.clog 2 (r₁*(2*l+1)+1)) outside₁
        ⌈publicWork (task.cube.n+1) scales.α r₁ (l+1) (R₁+1)⌉₊
        ⌈localWork (task.cube.n+1) (E+2) scales.α ξ₁ r₁ (l+1) (R₁+1)⌉₊ reader.charge (R₁+1) params₁ scalars₁ := by
  let shape := cal.frozenWriterPostShape grid qpos position chart reader chargeFit
  exact actualFeasibility (cal.frozenDeployedFeasiblePost grid qpos position chart reader chargeFit rate)
    shape.1 shape.2.1 shape.2.2.1 (cal.frozenWriterFinishWindows grid qpos position chart reader chargeFit rate)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarPhysicalPostOperands.lean
section

/-! # The deployed native post request at the chosen physical calendar -/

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
set_option cleanup.letToHave false in
set_option maxRecDepth 15000 in
set_option maxHeartbeats 4500000 in
/-- At the actual calibrated control address, every original positive startup and
its recorded header give the physical request for the post-call execution. -/
noncomputable def SignedCalendarAt.frozenPostWriterAt
    (rate : CalendarPostRateAt cube b φ q adv c charge (l+1)) (live : Fin pins₁ → Bool) :
    cal.NativeWriterFamily grid qpos position chart reader chargeFit live :=
  cal.postOperandsWithFeasible grid qpos position chart reader chargeFit
    (cal.frozenWriterFeasible grid qpos position chart reader chargeFit rate) live

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarPostClockAtSource.lean
section

/-! # Scalar clock read directly from the deployed physical post request -/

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


local_atom "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local_atom "ctl₁" => RoutingOutputs.controlsBase origin₁
  (selectedTask).cube.cables (selectedTask).cube.cells (directory₁).entries ((directory₁).teams*(directory₁).sites)
local_atom "offsets₁" =>
  (RoutingOutputs.bases origin₁ (selectedTask).cube.cables (selectedTask).cube.cells (directory₁).entries).ends
local_atom "guesses₁" => Fintype.card (Guess (Fin params₁) reader.gridRank
  (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))

local_atom "publicRoute" => routingExtension (signedBudgetWords w₁ outside₁)
  directory₁ origin₁ (selectedTask).cube.cables (selectedTask).cube.cells
local notation3 (prettyPrint := false) "placed₁" u => reader.frozenTaskPlacement selectedTask initial₁ u publicRoute
local notation3 (prettyPrint := false) "pin₁" u => CubeHeaderInstall.pinFields (placed₁ u).extension
  (Allocation.stop fresh₁ cap₁ (table₁).size (located₁).outputs w₁ w₁) (selectedTask).cube.header.d
  ((selectedTask).cube.n+1) ((selectedTask).cube.h*(selectedTask).cube.b) (selectedTask).cube.header.blocks cap₁
  (BorderVNP.Cube.Physical.declarationCap (selectedTask).cube.n (selectedTask).cube.header.d
    (selectedTask).cube.header.blocks (selectedTask).cube.b (selectedTask).cube.h (selectedTask).cube.s)
local_atom "stripe₁" => GeometryAdviceRate.stripeWidth
  (GeometryOutput.packetCount cap₁ (table₁).size (located₁).outputs w₁*w₁) r₁
local notation3 (prettyPrint := false) "fields₁" u => Allocation.fields (pin₁ u) fresh₁ cap₁ (table₁).size
  (located₁).outputs w₁ ((initial₁).literal/4) stripe₁
local notation3 (prettyPrint := false) "packet₁" u => reader.packetAt (ReaderPlacement.inArena initial₁
  (placed₁ u).valuation (placed₁ u).entry (placed₁ u).totals (fields₁ u))


local_atom "ad₁" => adviceOffsetWith (prog₁) r₁ 32 64 w₁ (l+1)
local_atom "rawTally" => SignedTaskArena.rawAddress initial₁
  (selectedTask).cube.header.profile (selectedTask).cube.n (selectedTask).cube.header.d (selectedTask).cube.header.cap

open TeamContraction.JointHeader
local notation3 (prettyPrint := false) "boot(" live ")" => (boots₁).2.choose live

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4500000 in
private noncomputable def clockOnPhysicalStarts
    (rate : CalendarPostRateAt cube b φ q adv c charge (l+1)) (live : Fin pins₁ → Bool) : PSigma fun P : Prop => P :=
  ⟨∀ x active u fields seen,
      (cal.frozenPostWriterAt grid qpos position chart reader chargeFit rate live x active u fields seen).Charge →
        PinStart.ChargedPost (selectedTask).id (fun v => (boot(live) x v).start) (selectedCost).argumentsCalls
          selectedTask initial₁ (6+3*reader.gates+readerInputs) pins₁ qdim w₁ public₁ local₁ finish₁ read₁ active u, fun _ _ _ _ _ actual => actual⟩

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4500000 in
/-- At any actual positive start, the charge of the physical request pays the
displayed clocks for this particular deployed packet and its received words. -/
theorem SignedCalendarAt.frozenPostWriterClockAt
    (rate : CalendarPostRateAt cube b φ q adv c charge (l+1)) (live : Fin pins₁ → Bool) :
    (clockOnPhysicalStarts cal grid qpos position chart reader chargeFit rate live).1 :=
  (clockOnPhysicalStarts cal grid qpos position chart reader chargeFit rate live).2

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarPublishedImage.lean
section

/-! # The routing image and signed controls at the installed publication addresses -/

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

set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 14000000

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


open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round Cover
open EnrichedOuter

attribute [local instance] portFintype
local_atom "plan₁" => cal.seed.choose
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
local_atom "names₁" => (cal.frozenWitness).routedFine position
local_atom "sites₁" => (Fintype.equivFin (names₁).Site).toEmbedding
local_atom "edges₁" => (Fintype.equivFin (names₁).Edge).toEmbedding
local_atom "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local_atom "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local_atom "x₁" => fun _ : Unit => false
local_atom "widths₁" => fun i => Fintype.card (Machine.Guess S (d₁+1)
  (fun _ _ => 60*logWidth (r₁) (l+1)) i)
local_atom "slots₁" => fun i => Fintype.equivFin (Machine.Guess S (d₁+1)
  (fun _ _ => 60*logWidth (r₁) (l+1)) i)
local_atom "fit₁" => (plan₁).profile_order_fits widths₁ slots₁
local notation3 (prettyPrint := false) "seed₁" v => (plan₁).frozenLeaf (tape₁) (order₁) position cal.frozenWitness tag₁
  sites₁ edges₁ ports₁ v x₁
local_atom "geoSeed" => ((plan₁).execute (tape₁) (order₁) position Unit).choose
local notation3 (prettyPrint := false) "code₁" v => (plan₁).compiled.machine.nativeCode (seed₁ v) geoSeed x₁ rfl widths₁ slots₁ fit₁

open Packing.RoutingOutputs

local_atom "fresh₁" => (initial₁).next+7*(dir₁).candidates
local_atom "actualTask" => cal.frozenTask grid qpos position chart reader chargeFit
local_atom "table₁" => (located₁).raw.reserve ceiling₁
local_atom "origin₁" => Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁

/-- Every profile return stores the routing table used for publication and
the 37 unreduced controls of the installed signed task, at its actual
physical output address. -/
theorem SignedCalendarAt.frozenSites_publication_image
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (history : (packHistory (seed₁ values) (plan₁).compiled.machine.epoch T₁).Index)
    {guess clock : ℕ} {body : Code} {pub : Arg → Word w₁} {macros : TeamOpcode.Macros w₁ 8}
    {reg : RoutingISA.Bank w₁} {mem : Memory w₁} {ok : Prop} {resident : (Fin guess → Bool) → Memory w₁ → Prop}
    (paths : ProfilePaths body guess pub macros reg mem ok clock origin₁
      (nativeTableWords table₁ (((code₁ values) history).val)) resident)
    (run : Returns body pub macros reg mem) :
    let cs := CoverScale.sites (Cube D) (EnrichedOuter.depth S (d₁+1) T₁)
    let cables := (boundaryShape S (d₁+1) T₁).edges+4*(R₁+1)*tiles
    let native := (actualTask).withNetwork cs cables
    let ctrl := controlsBase origin₁ native.cube.cables native.cube.cells ((EnrichedOuter.fan (K:=F) (e:=paid) S)^T₁*tiles) ((R₁+1)*tiles)
    cal.frozenPacketImage grid qpos position chart reader chargeFit values history (readings run.val.2.2) ∧
      ∀ i : Fin 37, readings run.val.2.2 (ctrl+i.val)=native.controls i.val := by
  intro cs cables native ctrl
  have address := (located₁).reserved_size
  rw [address] at paths
  have stored := cal.frozenSites_prepared_packet grid qpos position chart reader chargeFit values history paths run
  refine ⟨stored,?_⟩
  have cell : (actualTask).cube.cells=cs := by
    change CoverScale.sites (Cube D) (EnrichedOuter.depth S _ T₁) = _
    dsimp only [cs]
    rw [grid.depth_eq]
  have lines : (actualTask).cube.cables=cables := by
    change (boundary S _ T₁).edges+4*((R₁+1)*CoverScale.sites (Cube D) _) = _
    dsimp only [cables]
    rw [grid.depth_eq,grid.tiles_eq,Nat.mul_assoc]
    rfl
  have same : native=actualTask :=
    (congrArg₂ (actualTask).withNetwork cell.symm lines.symm).trans (SignedTaskArena.Layout.withNetwork_self _)
  intro i
  change readings run.val.2.2 (controlsBase origin₁ cables cs ((EnrichedOuter.fan (K:=F) (e:=paid) S)^T₁*tiles) ((R₁+1)*tiles)+i.val)=_
  rw [address]
  exact (stored.2.1 i).trans (congrArg (fun t : SignedTaskArena.Layout => t.controls i.val) same).symm

open Packing.CellAddressCircuit

private theorem imageAtBase {sites cables ports cells d k w nOld nLive : ℕ}
    {σ : Type*} [Fintype σ] {fields : Fields sites cables ports cells d k w σ}
    {old : Fin nOld → Fin sites} {live : Fin nLive → Fin ports} {branch : σ → Bool}
    {fromAddr toAddr : ℕ} {ram : ℕ → ℕ} (eqn : toAddr=fromAddr)
    (image : Image fields old live branch fromAddr ram) : Image fields old live branch toAddr ram :=
  eqn.symm ▸ image

private noncomputable def originalRoutingImages
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (history : (packHistory (seed₁ values) (plan₁).compiled.machine.epoch T₁).Index)
    {guess clock : ℕ} {body : Code} {pub : Arg → Word w₁} {macros : TeamOpcode.Macros w₁ 8}
    {reg : RoutingISA.Bank w₁} {mem : Memory w₁} {ok : Prop} {resident : (Fin guess → Bool) → Memory w₁ → Prop}
    (paths : ProfilePaths body guess pub macros reg mem ok clock origin₁
      (nativeTableWords table₁ (((code₁ values) history).val)) resident)
    (run : Returns body pub macros reg mem) :=
  let haveWords := cal.frozenSites_publication_image grid qpos position chart reader chargeFit values history paths run
  let sameAddress := congrArg (fun gates => Allocation.dest fresh₁ cap₁ gates (located₁).outputs w₁) (located₁).reserved_size
  let original := (plan₁).frozen_routing_image tape₁ order₁ position cal.frozenWitness tag₁ sites₁ edges₁ ports₁
    values x₁ history dir₁ grid.sites_pos _ _ _ _ haveWords.1.1
  PLift.up (And.intro (imageAtBase sameAddress haveWords.1.1) (imageAtBase sameAddress original))

/-- The emitted original-slot and live-bit image lies at the actual reserved
table's destination in the RAM of this very return. -/
theorem SignedCalendarAt.frozenSites_native_image
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (history : (packHistory (seed₁ values) (plan₁).compiled.machine.epoch T₁).Index)
    {guess clock : ℕ} {body : Code} {pub : Arg → Word w₁} {macros : TeamOpcode.Macros w₁ 8}
    {reg : RoutingISA.Bank w₁} {mem : Memory w₁} {ok : Prop} {resident : (Fin guess → Bool) → Memory w₁ → Prop}
    (paths : ProfilePaths body guess pub macros reg mem ok clock origin₁
      (nativeTableWords table₁ (((code₁ values) history).val)) resident)
    (run : Returns body pub macros reg mem) :
    type_of% ((originalRoutingImages cal grid qpos position chart reader chargeFit values history paths run).down.1) :=
  (originalRoutingImages cal grid qpos position chart reader chargeFit values history paths run).down.1

/-- The geometry writer reads those same entries as the original verifier's
site rows and as its live ports, numbered by team and grid tile. -/
theorem SignedCalendarAt.frozenSites_routing_image
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (history : (packHistory (seed₁ values) (plan₁).compiled.machine.epoch T₁).Index)
    {guess clock : ℕ} {body : Code} {pub : Arg → Word w₁} {macros : TeamOpcode.Macros w₁ 8}
    {reg : RoutingISA.Bank w₁} {mem : Memory w₁} {ok : Prop} {resident : (Fin guess → Bool) → Memory w₁ → Prop}
    (paths : ProfilePaths body guess pub macros reg mem ok clock origin₁
      (nativeTableWords table₁ (((code₁ values) history).val)) resident)
    (run : Returns body pub macros reg mem) :
    type_of% ((originalRoutingImages cal grid qpos position chart reader chargeFit values history paths run).down.2) :=
  (originalRoutingImages cal grid qpos position chart reader chargeFit values history paths run).down.2

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarIssuedArgumentAddresses.lean
section

/-! # The native argument addresses in the installed signed calendar -/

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
local_atom "R₁" => b.physical.teamsPred (l+1)
local_atom "w₁" => b.physical.word (l+1)
local_atom "ξ₁" => (scales.τ:ℝ)/5
local_atom "ℓ₁" => TeamScales.link (ξ₁) (R₁+1) (l+1)
local_atom "d₁" => CoverScale.initialDepth (Cube D) (r₁) (l+1)-1
local_atom "axes" => Fintype.card (Cube D)
local_atom "tiles" => GridHosts.tileCount axes (d₁)
local_atom "prog₁" => cube.signedSiteProgram paid
local_atom "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)

variable (grid : LocatedSignedGridAt cube b header (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local_atom "T₁" => epochs scales.τ (l+1)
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

local_atom "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local_atom "table₁" => (located₁).raw.reserve ceiling₁
local_atom "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local_atom "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local_atom "fresh₁" => (initial₁).next+7*(directory₁).candidates
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit

local_atom "addresses" => reader.deployedReferenceAddresses initial₁ selectedTask directory₁
  (adviceOffsetWith prog₁ r₁ 32 64 w₁ (l+1)) outside₁ fresh₁ cap₁ (table₁).size (located₁).outputs w₁

local_atom "planner" => cal.frozenPlannerTask grid qpos position chart reader chargeFit
local_atom "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local_atom "cells₁" =>
  CoverScale.sites (Cube D) (EnrichedOuter.depth S (d₁+1) T₁)
local_atom "cables₁" =>
  (boundaryShape S (d₁+1) T₁).edges+4*(R₁+1)*tiles
local_atom "live₁" => (R₁+1)*tiles


/-- Project the installed network rectangle to its native addresses before
substituting the field calendar's physical layout. -/
private theorem addresses_of_rectangle (task : SignedTaskArena.Layout) (cells cables : ℕ)
    (dir : Directory.Layout) (origin ports : ℕ) (portEq : ports=dir.teams*dir.sites)
    (shape : task.withNetwork cells cables=task) :
    let before := RoutingOutputs.bases origin cables cells dir.entries
    let after := RoutingOutputs.bases origin task.cube.cables task.cube.cells dir.entries
    before.ends=after.ends ∧
      RoutingOutputs.controlsBase origin cables cells dir.entries ports=
        RoutingOutputs.controlsBase origin task.cube.cables task.cube.cells dir.entries (dir.teams*dir.sites) ∧
      before.livePairs=after.livePairs ∧ ports=dir.teams*dir.sites := by
  have cellEq : cells=task.cube.cells := congrArg (fun t : SignedTaskArena.Layout => t.cube.cells) shape
  have cableEq : cables=task.cube.cables := congrArg (fun t : SignedTaskArena.Layout => t.cube.cables) shape
  subst cells cables ports
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- The planner and the deployed writer read the same offsets table,
control array, live-pair table and port count. -/
theorem SignedCalendarAt.issuedArgumentAddresses :
    let task := selectedTask
    let dir := directory₁
    let before := RoutingOutputs.bases origin₁ cables₁ cells₁ dir.entries
    let after := RoutingOutputs.bases origin₁ task.cube.cables task.cube.cells dir.entries
    before.ends=after.ends ∧
      RoutingOutputs.controlsBase origin₁ cables₁ cells₁ dir.entries live₁=
        RoutingOutputs.controlsBase origin₁ task.cube.cables task.cube.cells dir.entries (dir.teams*dir.sites) ∧
      before.livePairs=after.livePairs ∧ live₁=dir.teams*dir.sites :=
  addresses_of_rectangle selectedTask cells₁ cables₁ directory₁ origin₁ live₁ rfl
    (cal.frozenEarlyTask grid qpos position chart reader chargeFit)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarPlannerPostAtSource.lean
section

/-! # The planner post request at the actual startup, prefix and observed header -/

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
open RoutingISA.Evaluator.ScheduleClock TeamContraction.JointHeader
local_atom "public₁" => ⌈publicWork (cube.pred+1) scales.α (r₁) (l+1) (R₁+1)⌉₊
local_atom "local₁" => ⌈localWork (cube.pred+1) (E+2) scales.α (ξ₁) (r₁) (l+1) (R₁+1)⌉₊
local_atom "route₁" => 512*(cube.pred+1+BorderVNP.Cube.Tally.selectorWidth cube.pred cube.copies cube.h+1)
local_atom "fixed₁" => (CubeConstants.install (cube.cubeID paid)).slots
local_atom "argWidth" => BorderVNP.Cube.Tally.argumentWidth cube.pred cube.b cube.h cube.copies cube.width
local_atom "finish₁" => ScheduleClock.cubeCoefficient cube.pred cube.b cube.h cube.copies cube.width argWidth
local_atom "read₁" => BorderVNP.Cube.TeamRowClock.physicalCoefficient cube.pred cube.b cube.h cube.copies cube.width

local_atom "selectedCost" => uniformWindows r₁ (R₁+1) outside₁ public₁ local₁ route₁ fixed₁ finish₁ read₁


local_atom "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local_atom "ctl₁" => RoutingOutputs.controlsBase origin₁
  (selectedTask).cube.cables (selectedTask).cube.cells (directory₁).entries ((directory₁).teams*(directory₁).sites)
local_atom "seedDir" => freeDirectory R₁ r₁
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) ℓ₁ tiles (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local_atom "cellsₚ" => CoverScale.sites (Cube D) (EnrichedOuter.depth S (d₁+1) T₁)
local_atom "cablesₚ" => (boundaryShape S (d₁+1) T₁).edges+4*(R₁+1)*tiles
local_atom "portsₚ" => (R₁+1)*tiles
local_atom "routedₚ" => RoutingOutputs.bases origin₁ cablesₚ cellsₚ (directory₁).entries
local_atom "controlₚ" => RoutingOutputs.controlsBase origin₁ cablesₚ cellsₚ (directory₁).entries portsₚ

set_option cleanup.letToHave false in
set_option maxRecDepth 15000 in
set_option maxHeartbeats 6500000 in
private noncomputable def nativePlannerRequests
    (rate : CalendarPostRateAt cube b φ q adv c charge (l+1)) (live : Fin pins₁ → Bool) :
    PSigma fun family : Type => family :=
  let B := (boots₁).2.choose live
  let actual := cal.frozenPostWriterAt grid qpos position chart reader chargeFit rate live
  let plan := cal.frozenPlannerTask grid qpos position chart reader chargeFit
  let layoutEq := (cal.frozenEarlyTask grid qpos position chart reader chargeFit).symm.trans
    (cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit)
  have dirEq : directory₁=seedDir := (cal.frozenSourceRoom grid qpos position chart reader chargeFit).1
  have ctlEq : ctl₁=controlₚ := (cal.issuedArgumentAddresses grid qpos position chart reader chargeFit).2.1.symm
  ⟨_,fun x active (u : Fin (R₁+1)) fields seen =>
    let orig := actual x active u fields seen
    let landed : PinStart.JointPrefix plan.id (fun i => (B x i).start) := active
    let req := orig.atLayout layoutEq landed HEq.rfl seedDir dirEq (routedₚ).ends controlₚ
      (routedₚ).livePairs portsₚ ctlEq
    have budgetAt : (scales.chosenSignedWindows cube E (l+1) r₁).argumentsCalls=req.budget := by
      change (scales.chosenSignedWindows cube E (l+1) r₁).argumentsCalls=(selectedCost).argumentsCalls
      exact JointSchedule.normalizedArgumentBudget (b:=b) (cube:=cube) (l:=l)
    show {p : FragmentRows.WriterPostRequest plan (B x) landed u //
      p.fields.bits=fields.bits ∧ (p.Charge → orig.Charge) ∧
        (scales.chosenSignedWindows cube E (l+1) r₁).argumentsCalls=p.budget} from
    ⟨req,orig.atLayout_header layoutEq landed HEq.rfl seedDir dirEq _ _ _ _ ctlEq,
      orig.chargedOfLayout layoutEq landed HEq.rfl seedDir dirEq _ _ _ _ ctlEq,budgetAt⟩⟩

set_option cleanup.letToHave false in
set_option maxRecDepth 15000 in
set_option maxHeartbeats 6500000 in
/-- The planner runs on this original returning startup and its actual
observed header. Its native charge pays the deployed request on the same
team, with precisely the chosen argument-call budget. -/
noncomputable def SignedCalendarAt.frozenPlannerPostAt
    (rate : CalendarPostRateAt cube b φ q adv c charge (l+1)) (live : Fin pins₁ → Bool) :
    (nativePlannerRequests cal grid qpos position chart reader chargeFit rate live).1 :=
  (nativePlannerRequests cal grid qpos position chart reader chargeFit rate live).2

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarPlannerSourceData.lean
section

/-! # The pointwise data family of the planner's physical post request -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.SignedTaskArena Routing JointHeader

/-- Families of data indexed by an original positive startup, its returning
prefix and the header physically observed on its team. -/
def OriginalWriterDataShape {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    {pin : Fin d → Bool} (task : SignedTaskArena.Layout)
    (boot : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
    (L : WireLayout (R+1) r link) (fixed : Block (R+1)) : Type 1 :=
  (x : {ext // PositiveExterior G args pin w ext}) →
    (_active : PinStart.JointPrefix task.id (fun i => (boot x i).start)) → (_u : Fin (R+1)) →
    (fields : PositiveFields task.cube.header.profile task.cube.n task.cube.header.d task.cube.header.cap task.cube.teams task.dim w) →
    (_seen : fields.bits=observed L x.val fixed) → Type

end TeamContraction.ProcessorSlots.BootedPinStart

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
local_atom "budget₁" => adv (adviceScale b.σ b.ρ (l+1))
local_atom "pins₁" => (pairedTableParameters (l+1) (size₁)+2)*(budget₁+6)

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

local_atom "layout₁" => cal.frozenLayout chart reader chargeFit
local_atom "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit

local_atom "planner₁" => cal.frozenPlannerTask grid qpos position chart reader chargeFit
local_atom "hold₁" => cal.frozenRouteBlock chart reader chargeFit
local_atom "boots₁" => cal.frozenSites_boots grid qpos position chart reader chargeFit hold₁

private noncomputable def plannerSourceShape (live : Fin pins₁ → Bool) : Type 1 :=
  BootedPinStart.OriginalWriterDataShape selectedTask ((boots₁).2.choose live) layout₁ hold₁

set_option cleanup.letToHave false in
set_option maxRecDepth 15000 in
set_option maxHeartbeats 6500000 in
/-- The type of a planner request with the original header bits, a transfer
of its charge to the deployed request, and the calibrated argument budget.
It can be supplied directly as the route decoder's pointwise data family. -/
noncomputable def SignedCalendarAt.PlannerSourceData
    (rate : CalendarPostRateAt cube b φ q adv c charge (l+1)) (live : Fin pins₁ → Bool) :
    plannerSourceShape cal grid qpos position chart reader chargeFit live :=
  fun x active u fields seen =>
    let original := cal.frozenPostWriterAt grid qpos position chart reader chargeFit rate live x active u fields seen
    {p : FragmentRows.WriterPostRequest planner₁ (((boots₁).2.choose live) x) active u //
      p.fields.bits=fields.bits ∧ (p.Charge → original.Charge) ∧
      (scales.chosenSignedWindows cube E (l+1) r₁).argumentsCalls=p.budget}

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarPublishSpace.lean
section

/-! # Address and cell capacity bounds for the rebuilt signed publisher -/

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
local_atom "dir₁" => freeDirectory (R₁) (r₁)
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description


open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round Cover
open EnrichedOuter Diagonal.CellEntries

attribute [local instance] portFintype
local_atom "plan₁" => cal.seed.choose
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

local_atom "physical₁" => cal.frozenSites grid qpos position chart reader chargeFit
local_atom "program₁" => (withStartup (signedBody (cube.cubeID paid))).program
local_atom "wired₁" => wiringWith (prog₁) (program₁) physical₁ (pins₁) (ℓ₁) (l+1) ec₁ (geo₁).fits
local_atom "names₁" => (cal.frozenWitness).routedFine position
local_atom "sites₁" => (Fintype.equivFin (names₁).Site).toEmbedding
local_atom "edges₁" => (Fintype.equivFin (names₁).Edge).toEmbedding
local_atom "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local_atom "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local_atom "x₁" => fun _ : Unit => false

local notation3 (prettyPrint := false) "seed₁[" v "]" => (plan₁).frozenLeaf (tape₁) (order₁) position
  cal.frozenWitness tag₁ sites₁ edges₁ ports₁ v x₁
local_atom "owners₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local_atom "free₁" => (physical₁).enrichedFree (prog₁) (program₁) (l+1) ec₁ ℓ₁
local_atom "task₁" => cal.frozenTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "netAt[" v "," h "]" =>
  EnrichedTape.network (pins:=pins₁) (prog₁) (geo₁).fits position free₁ grid.count
    (plan₁).compiled.machine (seed₁[v]) rfl h
local notation3 (prettyPrint := false) "stageAt[" v "," h "]" => ((packHistory (seed₁[v]) (plan₁).compiled.machine.epoch T₁).term h).val
local notation3 (prettyPrint := false) "cellsAt[" v "," h "]" => fun site : (netAt[v,h]).Site =>
  owners₁ (reduceMove (EnrichedOuter.depth S (d₁+1) T₁) ((stageAt[v,h]).route.origin site))
local notation3 (prettyPrint := false) "hostsAt[" v "," h "]" =>
  originalDescriptionRows (plan₁).compiled.machine (seed₁[v]) h dir₁ rfl (order₁)


open Packing.RoutingOutputs

/-- Bounds consumed by the private placement and seven-column publication
on a particular geometry array and a particular startup directory. -/
structure SignedPublicationSpace (a : StartupArena) (t : SignedTaskArena.Layout) (dir : Directory.Layout)
    (origin bufferExtent width : ℕ) : Prop where
  stop : t.cube.stop < 2^width
  cells : t.cube.cells ≤ 2^width
  span : a.next+7*dir.candidates ≤ origin
  rawRoom : a.next+7*dir.candidates ≤ t.cube.header.header
  ctl : controlsBase origin t.cube.cables t.cube.cells dir.entries (dir.teams*dir.sites)+8 < 2^width
  wordRoom : let loc := privateLayout a.frame origin t.cube.cables t.cube.cells dir.entries dir.description t.p.privateGap
    let tbl := bases origin t.cube.cables t.cube.cells dir.entries
    Directory.ISA.wordBound (Directory.ISA.placementBound dir loc.raw tbl.livePairs bufferExtent) < 2^width
  stride : t.cube.cellStride=bufferExtent

private theorem publicationSpaceOfRouting (a : StartupArena) (t : SignedTaskArena.Layout) (d : Directory.Layout)
    (origin budget width : ℕ) {tail : Prop}
    (bounds : budget<2^width ∧ t.cube.stop<2^width ∧ t.cube.cells≤2^width ∧
      a.next+7*d.candidates≤origin ∧ a.next+7*d.candidates≤t.cube.header.header ∧
      controlsBase origin t.cube.cables t.cube.cells d.entries (d.teams*d.sites)+8<2^width ∧ tail)
    (word : let ptr := bases origin t.cube.cables t.cube.cells d.entries
      Directory.ISA.wordBound (Directory.ISA.placementBound d ptr.privatePairs ptr.livePairs t.cube.cellStride)<2^width) :
    SignedPublicationSpace a t d origin t.cube.cellStride width :=
  ⟨bounds.2.1,bounds.2.2.1,bounds.2.2.2.1,bounds.2.2.2.2.1,bounds.2.2.2.2.2.1,word,rfl⟩

local_atom "cap₁" => SeedPlan.profileReserve (r₁) (l+1)
local_atom "ceiling₁" => geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) (r₁) (l+1)
local_atom "nativeDir" => freeDirectory R₁ r₁
  ((wired₁).program.length+(cutWidth (l+1)+extra₁)) ℓ₁ tiles (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local_atom "packetDir" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local_atom "outputBase" =>
  Allocation.dest ((initial₁).next+7*(packetDir).candidates) cap₁ ((located₁).raw.reserve ceiling₁).size (located₁).outputs w₁
local_atom "actual" => task₁
local_atom "rebuilt" => (actual).withNetwork
  (Fintype.card (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1)))
  ((boundaryShape S (d₁+1) T₁).edges+4*(R₁+1)*tiles)

set_option maxHeartbeats 3500000 in
/-- The public table uses the destination computed from the packet's literal
width. Its placement loops run on the directory whose literal width is read
from the deployed wiring. Both name the same allocated rows. -/
theorem SignedCalendarAt.frozenSites_publish_space (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1)) :
    SignedPublicationSpace initial₁ rebuilt nativeDir outputBase (actual).cube.cellStride w₁ := by
  let dest (d : Directory.Layout) := Allocation.dest ((initial₁).next+7*d.candidates) cap₁
    ((located₁).raw.reserve ceiling₁).size (located₁).outputs w₁
  let space (z : SignedTaskArena.Layout × Directory.Layout × Directory.Layout) :=
    SignedPublicationSpace initial₁ z.1 z.2.1 (dest z.2.2) (actual).cube.cellStride w₁
  have bound := cal.frozenPublicationRoom grid qpos position chart reader chargeFit routing
  have address := (cal.locatedGateTable_routing grid qpos position chart reader chargeFit routing).2.2.2.1
  have fitted : space (actual,cal.frozenDirectory,cal.frozenDirectory) :=
    publicationSpaceOfRouting initial₁ actual cal.frozenDirectory (dest cal.frozenDirectory)
      (TeamScales.exterior (ξ₁) (r₁) (l+1)) w₁ bound address
  have early := cal.frozenEarlyTask grid qpos position chart reader chargeFit
  have wired : nativeDir=cal.frozenDirectory := rfl
  have packet : packetDir=cal.frozenDirectory := (cal.frozenSourceRoom grid qpos position chart reader chargeFit).1
  have coordinates : ((rebuilt,nativeDir,packetDir) : SignedTaskArena.Layout × Directory.Layout × Directory.Layout) =
      (actual,cal.frozenDirectory,cal.frozenDirectory) :=
    Prod.ext early (Prod.ext wired packet)
  exact (congrArg space coordinates).mpr fitted

local notation3 (prettyPrint := false) "original[" v "," h "]" =>
  originalDescriptionRows (plan₁).compiled.machine (seed₁[v]) h nativeDir rfl (order₁)

set_option maxHeartbeats 3500000 in
/-- For the row numbering of this same native directory, each cell's own
published records fit the rebuilt task. The global scan fits the stride
from the actual selected task at every cell. -/
theorem SignedCalendarAt.frozenSites_publish_cells
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (history : (packHistory (seed₁[values]) (plan₁).compiled.machine.epoch T₁).Index) :
    ∀ c, (Packing.CellAddresses.suppliedSize (netAt[values,history]) (cellsAt[values,history]) c+
      (actual).p.privateGap+(∑ j : Fin J₁,
        if (cellsAt[values,history]) ((original[values,history]) j)=c then description else 0)
        ≤ (rebuilt).cube.cellStride) ∧
      Packing.CellAddresses.suppliedSize (netAt[values,history]) (cellsAt[values,history]) c+
        (actual).p.privateGap+J₁*description ≤ (actual).cube.cellStride := by
  have bounds := cal.frozenSites_placement_extents grid qpos position chart reader chargeFit values history
  have stride := congrArg (fun t : SignedTaskArena.Layout => t.cube.cellStride)
    (cal.frozenEarlyTask grid qpos position chart reader chargeFit)
  intro c
  exact ⟨(bounds.2 c).1.trans_eq stride.symm,(bounds.2 c).2.trans_eq bounds.1.symm⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarPlannerNetwork.lean
section

/-! # Native chart and address fields of the frozen report planner -/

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

variable (grid : LocatedSignedGridAt cube b header (l+1))
    (qpos : 1 ≤ Q)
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


open Packing.RoutingOutputs CellMacro.Generator

open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical

private theorem networkAtLayout {ar br : CubeArena.Layout} {D s n d k b J A : ℕ}
    {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ} {N : Network D P bits}
    {cell : N.Site → Fin ar.cells} {aux : N.Site → ℕ} {siteID : N.Site ↪ Fin s}
    {edgeID : N.Edge ↪ Fin ar.cables} {portID : P ↪ Fin n}
    {F : Fields s ar.cables n ar.cells d k b σ} {x : σ → Bool}
    {old : Fin J → Fin s} {ports : Fin A → Fin n} {origin : ℕ} {ram : ℕ → ℕ}
    (same : ar=br) (net : Represents N cell aux siteID edgeID portID F x)
    (ids : ∀ c, (F.cells c).val=c.val)
    (width : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^b)
    (image : Image F old ports x origin ram) :
    let idx := cast (congrArg (fun a : CubeArena.Layout => N.Site → Fin a.cells) same) cell
    let eid := cast (congrArg (fun a : CubeArena.Layout => N.Edge ↪ Fin a.cables) same) edgeID
    let fields := cast (congrArg (fun a : CubeArena.Layout => Fields s a.cables n a.cells d k b σ) same) F
    Represents N idx aux siteID eid portID fields x ∧ (∀ c, (fields.cells c).val=c.val) ∧
      (∀ c, guessedSize N idx c+siteSize N idx c aux+suppliedSize N idx c<2^b) ∧
      Image fields old ports x origin ram := by
  cases same
  exact ⟨net,ids,width,image⟩

set_option maxHeartbeats 16000000 in
/-- A complete frozen packet realizes the original network in the calibrated planner layout.
All identifiers, per-cell width bounds and RAM addresses use that same layout. -/
noncomputable def SignedCalendarAt.plannerNetworkOnPacket
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    :=
  let topology := cal.frozenWriterTopology grid qpos position chart reader chargeFit values
  let same := congrArg SignedTaskArena.Layout.cube (cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit)
  PLift.up <| fun hist ram (packet : cal.frozenPacketImage grid qpos position chart reader chargeFit values hist ram) =>
    let net := (topology hist).down
    networkAtLayout same net.1 (fun _ => rfl) net.2 packet.1

end Diagonal

end BorderVNP
end Computability
end OAI

end
