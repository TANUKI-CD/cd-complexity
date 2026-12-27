-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.DiagonalCalendarTaskRoom
import OAI.Computability.BorderVNP.DiagonalSourcePhysicalReportCursor
import OAI.Computability.BorderVNP.PackedRetainedSiteReportUse
import OAI.Computability.BorderVNP.PackedNativeDemandDestination
import OAI.Computability.BorderVNP.DiagonalCalendarMeanPairCapacity
import OAI.Computability.BorderVNP.DiagonalSignedDictionaryRoom
import OAI.Computability.BorderVNP.DiagonalCalendarPacketNumerals
import OAI.Computability.BorderVNP.DiagonalFrozenReportSiteRoom
import OAI.Computability.BorderVNP.DiagonalCalendarFundedReportIntervals
import OAI.Computability.BorderVNP.DiagonalChargedPostProjection

set_option Elab.async true

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalCalendarOriginalReport.lean
section

/-! # The original marked report returned by the calendar's installed signed site -/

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
set_option maxHeartbeats 1300000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {schedule₀ : PackedHistoryCircuit.Normalized.SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales schedule₀ (cube.pred+1) extra}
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
local_atom "J₁" => (EnrichedOuter.fan (e:=paid) schedule₀)^T₁*tiles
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
local_atom "task₁" => cal.frozenTask grid qpos position chart reader chargeFit

open GeometryAdviceRate TeamContraction.JointHeader Cube.Physical Packing.BottomReports DiagonalTallyCellReports
open CellEntries Shortening Shortening.Adaptive BorderVNP.Epoch.Round Diagonal.ExternalSew.RowTrace
attribute [local instance] portFintype

local_atom "blank" => TimedProcessor.scaleData (signedProgram (cube.cubeID paid)).program
  (siteLibrary SparseExterior.driver) (fun _ : Fin 8 => some false) (geo₁) (fun _ _ => 0) (fun _ _ => 0)
  (fun _ _ => false) (fun _ _ _ => false)
local_atom "P₁" => (withStartup (signedBody (cube.cubeID paid))).program
local_atom "nameSite" => (Fintype.equivFin (cal.frozenWitness.routedFine position).Site).toEmbedding
local_atom "nameEdge" => (Fintype.equivFin (cal.frozenWitness.routedFine position).Edge).toEmbedding
local_atom "namePort" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local_atom "data₁" => cal.frozenSites grid qpos position chart reader chargeFit
local_atom "t₁" => (located₁).raw.reserve ceiling₁
local_atom "external₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local_atom "wired₁" => wiringWith (prog₁) (P₁) (data₁) (pins₁) (ℓ₁) (l+1) (ec₁) (geo₁).fits

/-- Replacing the blank routing layout by the measured one for a native declaration keeps
the same installed source, including all original signed columns and the frozen gate table. -/
theorem SignedCalendarAt.frozenSites_on_returned_layout (later : Routing.WireLayout (R₁+1) (r₁) (ℓ₁))
    (same : (layout₁).header=later.header) :
    data₁ = reader.deployedFrozenSites (K:=F) (paid:=paid) (aux:=φ ∘ cube.table) (q:=q) (k:=l) (s:=size₁) (ord:=ord)
      (C:=common) (chart:=chart) (R:=R₁) (r:=r₁) (rw:=w₁) (pinWidth:=budget₁+6)
      (a:=a₁) (link:=ℓ₁) (ec:=ec₁) («axes»:=axes) (d:=d₁) (gridOrder:=order₁)
      (reserve:=cap₁) (o:=(located₁).outputs) (field:=w₁) (prog₁) (P₁) blank (geo₁).fits cal.frozenWitness position
      nameSite nameEdge namePort copies₁ ((EnrichedOuter.fan (e:=paid) schedule₀)^T₁) header later t₁ task₁ external₁ := by
  exact reader.deployedFrozenSites_header (K:=F) (paid:=paid) (aux:=φ ∘ cube.table) (q:=q) (k:=l) (s:=size₁) (ord:=ord)
      (C:=common) (chart:=chart) (R:=R₁) (r:=r₁) (rw:=w₁) (pinWidth:=budget₁+6)
      (a:=a₁) (link:=ℓ₁) (ec:=ec₁) («axes»:=axes) (d:=d₁) (gridOrder:=order₁)
      (reserve:=cap₁) (o:=(located₁).outputs) (field:=w₁) (prog₁) (P₁) blank (geo₁).fits cal.frozenWitness position
    nameSite nameEdge namePort copies₁ ((EnrichedOuter.fan (e:=paid) schedule₀)^T₁) header (layout₁) t₁ task₁ external₁ later same

local_atom "tag" => ParseTable.signedLiteralCode (s:=size₁) ord
local_atom "channels" => (groupedGridRows (tape₁) axes d₁ (order₁) position copies₁).edge
local_atom "groups" => (Equiv.refl (Fin tiles)).toEmbedding
local_atom "orderJ" => finProdFinEquiv.symm.trans
  ((Equiv.refl (Fin ((EnrichedOuter.fan (e:=paid) schedule₀)^T₁))).prodCongr (order₁))
local_atom "origin₁" => Allocation.dest
  ((initial₁).next+7*(dir₁).candidates) cap₁ (t₁).size (located₁).outputs w₁
local_atom "control₁" => RoutingOutputs.controlsBase (origin₁)
  (task₁).cube.cables (task₁).cube.cells (dir₁).entries ((dir₁).teams*(dir₁).sites)
local_atom "report₁" => DiagonalTallyAllocation.reportLayout (task₁).before (task₁).after
  (initial₁).frame (control₁) (task₁).p.parameters (task₁).p.siteWidth (task₁).p.bodyCap (task₁).cube.stop

/-- The source bundle has the signed report frame's true storage widths, regardless of
the local base, real receiving address or chosen site's fine assignment. -/
theorem SignedCalendarAt.frozenSites_report_shape :
    (report₁).fieldWidth=header*logWidth r₁ (l+1) ∧
    (report₁).bodyCap=BottomGridBank.bodyBudget (seedBoxCapacity (l+1) r₁ axes d₁ (Fintype.card (Direction axes))) :=
  ⟨rfl,rfl⟩

local_atom "sourceBundle" => cal.frozenWitness.retainedBundle
  (copies:=copies₁) position (orderJ) tag nameSite nameEdge namePort channels groups

/-- Every actual received source ordinal contains the complete original marked report
of the deployed calendar witness. The emitting literal is fixed before the pin, while
the routing layout, receiving team, source position and live use assignment may vary. -/
theorem SignedCalendarAt.frozenSites_received_original
    (later : Routing.WireLayout (R₁+1) (r₁) (ℓ₁)) (same : (layout₁).header=later.header)
    (pin : Fin pins₁ → Bool) (wire : Exterior (R₁) (r₁) (ℓ₁) → Bool)
    (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R₁+1)) (runs : Fin (R₁+1) → TeamHistory (w₁))
    (ib hb sb : Fin (R₁+1) → ℕ)
    (delivery : ReturnedDelivery (wired₁) pin wire later (dir₁) pp lp owner (task₁).cube.cellBank
      (task₁).cube.cellStride runs (fun u => Wiring.pinLayout (wired₁) u (ib u) (hb u) (sb u)))
    (boxBase : Fin J₁ → ℕ) (bank : Fin J₁ → ℕ → Bool) (j : Fin J₁) :
    let slot := fun i : Fin J₁ => (task₁).cube.cellBank+(pp i.val).1*(task₁).cube.cellStride+(pp i.val).2
    (sourceBundle slot boxBase bank j).delivered report₁ description (readings (runs (owner (pp j.val).1)).history.val.2.2) := by
  intro slot
  obtain ⟨dirEq,_,_,room,_,tail,_,_,short,total,_⟩ := cal.frozenSourceRoom grid qpos position chart reader chargeFit
  have installed := cal.frozenSites_on_returned_layout grid qpos position chart reader chargeFit later same
  have widths := cal.frozenSites_report_shape grid qpos position chart reader chargeFit
  apply reader.deployedFrozenSites_routedMarked (K:=F) (paid:=paid) (aux:=φ ∘ cube.table) (q:=q) (k:=l) (s:=size₁) (ord:=ord)
      (C:=common) (chart:=chart) (R:=R₁) (r:=r₁) (rw:=w₁) (pinWidth:=budget₁+6)
      (a:=a₁) (link:=ℓ₁) (ec:=ec₁) («axes»:=axes) (d:=d₁) (gridOrder:=order₁)
      (reserve:=cap₁) (o:=(located₁).outputs) (field:=w₁) (prog₁) (P₁) blank (geo₁).fits cal.frozenWitness position
    nameSite nameEdge namePort copies₁ ((EnrichedOuter.fan (e:=paid) schedule₀)^T₁) header later t₁ task₁ external₁ pin wire pp lp owner runs
    ib hb sb _ _ _ _ _ j report₁ widths.1 widths.2 (boxBase j) copies₁ (bank j)
  · rw [←installed]
    rw [←same]
    exact Eq.mp (congrArg (fun actual : Directory.Layout =>
      ReturnedDelivery (wired₁) pin wire later actual pp lp owner (task₁).cube.cellBank
        (task₁).cube.cellStride runs (fun u => Wiring.pinLayout (wired₁) u (ib u) (hb u) (sb u))) dirEq.symm) delivery
  · rw [←same]
    exact room
  · exact tail
  · exact short
  · exact total

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarPlacedOriginal.lean
section

/-! # The placed, numbered original reports of a returned calendar history -/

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
set_option maxHeartbeats 1300000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {schedule₀ : PackedHistoryCircuit.Normalized.SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales schedule₀ (cube.pred+1) extra}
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
local_atom "J₁" => (EnrichedOuter.fan (e:=paid) schedule₀)^T₁*tiles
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
local_atom "task₁" => cal.frozenTask grid qpos position chart reader chargeFit

open GeometryAdviceRate TeamContraction.JointHeader Cube.Physical Packing.BottomReports DiagonalTallyCellReports
open CellEntries Shortening Shortening.Adaptive BorderVNP.Epoch.Round Diagonal.ExternalSew.RowTrace
attribute [local instance] portFintype

local_atom "blank" => TimedProcessor.scaleData (signedProgram (cube.cubeID paid)).program
  (siteLibrary SparseExterior.driver) (fun _ : Fin 8 => some false) (geo₁) (fun _ _ => 0) (fun _ _ => 0)
  (fun _ _ => false) (fun _ _ _ => false)
local_atom "P₁" => (withStartup (signedBody (cube.cubeID paid))).program
local_atom "nameSite" => (Fintype.equivFin (cal.frozenWitness.routedFine position).Site).toEmbedding
local_atom "nameEdge" => (Fintype.equivFin (cal.frozenWitness.routedFine position).Edge).toEmbedding
local_atom "namePort" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local_atom "data₁" => cal.frozenSites grid qpos position chart reader chargeFit
local_atom "t₁" => (located₁).raw.reserve ceiling₁
local_atom "external₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local_atom "wired₁" => wiringWith (prog₁) (P₁) (data₁) (pins₁) (ℓ₁) (l+1) (ec₁) (geo₁).fits

local_atom "tag" => ParseTable.signedLiteralCode (s:=size₁) ord
local_atom "channels" => (groupedGridRows (tape₁) axes d₁ (order₁) position copies₁).edge
local_atom "groups" => (Equiv.refl (Fin tiles)).toEmbedding
local_atom "orderJ" => finProdFinEquiv.symm.trans
  ((Equiv.refl (Fin ((EnrichedOuter.fan (e:=paid) schedule₀)^T₁))).prodCongr (order₁))
local_atom "origin₁" => Allocation.dest
  ((initial₁).next+7*(dir₁).candidates) cap₁ (t₁).size (located₁).outputs w₁
local_atom "control₁" => RoutingOutputs.controlsBase (origin₁)
  (task₁).cube.cables (task₁).cube.cells (dir₁).entries ((dir₁).teams*(dir₁).sites)
local_atom "report₁" => DiagonalTallyAllocation.reportLayout (task₁).before (task₁).after
  (initial₁).frame (control₁) (task₁).p.parameters (task₁).p.siteWidth (task₁).p.bodyCap (task₁).cube.stop

local_atom "sourceBundle" => cal.frozenWitness.retainedBundle
  (copies:=copies₁) position (orderJ) tag nameSite nameEdge namePort channels groups

local_atom "plan₁" => cal.seed.choose
local_atom "x₁" => fun _ : Unit => false
local notation3 (prettyPrint := false) "seed₁[" v "]" => (plan₁).frozenLeaf (tape₁) (order₁) position
  cal.frozenWitness tag nameSite nameEdge namePort v x₁
local_atom "owners₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth schedule₀ (d₁+1) T₁+1))
local_atom "free₁" => (data₁).enrichedFree (prog₁) (P₁) (l+1) ec₁ ℓ₁
local notation3 (prettyPrint := false) "netAt[" v "," h "]" =>
  EnrichedTape.network (pins:=pins₁) (prog₁) (geo₁).fits position free₁ grid.count
    (plan₁).compiled.machine (seed₁[v]) rfl h
local notation3 (prettyPrint := false) "stageAt[" v "," h "]" => ((packHistory (seed₁[v]) (plan₁).compiled.machine.epoch T₁).term h).val
local notation3 (prettyPrint := false) "cellsAt[" v "," h "]" => fun site : (netAt[v,h]).Site =>
  owners₁ (reduceMove (EnrichedOuter.depth schedule₀ (d₁+1) T₁) ((stageAt[v,h]).route.origin site))
local notation3 (prettyPrint := false) "hostsAt[" v "," h "]" =>
  originalDescriptionRows (plan₁).compiled.machine (seed₁[v]) h dir₁ rfl (order₁)


open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs

/-- The actual signed packet of a named calendar history returns each original site's marked
bytes at the receiving host and address computed by the geometric demand table. -/
theorem SignedCalendarAt.frozenSites_placed_original
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (history : (packHistory (seed₁[values]) (plan₁).compiled.machine.epoch T₁).Index)
    (later : Routing.WireLayout (R₁+1) (r₁) (ℓ₁)) (same : (layout₁).header=later.header)
    (pin : Fin pins₁ → Bool) (wire : Exterior (R₁) (r₁) (ℓ₁) → Bool) :
    let N := netAt[values,history]
    let cell := cellsAt[values,history]
    let host := hostsAt[values,history]
    let dir := dir₁
    let live := (Equiv.refl (FreeBlock (R₁) tiles)).toEmbedding
    let cells := Fintype.card (Cube D → Deck (EnrichedOuter.depth schedule₀ (d₁+1) T₁+1))
    ∀ {sites cables ports levels keyWidth field : ℕ} {σ : Type} [Fintype σ]
      (aux : N.Site → ℕ) (sid : N.Site ↪ Fin sites) (eid : N.Edge ↪ Fin cables)
      (pid : FreeBlock (R₁) tiles ↪ Fin ports) (F₂ : Fields sites cables ports cells levels keyWidth field σ) (x : σ → Bool)
      (before placed : ℕ → ℕ) (owner : ℕ → Fin (R₁+1)) (runs : Fin (R₁+1) → TeamHistory (w₁))
      (ib hb sb : Fin (R₁+1) → ℕ),
      let tables := bases origin₁ cables cells dir.entries
      let pl := privateLayout (initial₁).frame origin₁ cables cells dir.entries dir.description (task₁).p.privateGap
      let pp := Directory.ISA.placement placed tables.privatePairs
      let lp := Directory.ISA.placement placed tables.livePairs
      Represents N cell aux sid eid pid F₂ x → (∀ c, (F₂.cells c).val=c.val) →
      (∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^field) →
      Image F₂ (sid ∘ host) (pid ∘ live ∘ finProdFinEquiv.symm) x origin₁ before →
      pl.Image before dir.entries placed → pl.Fits (w₁) before →
      ReturnedDelivery (wired₁) pin wire later dir pp lp owner (task₁).cube.cellBank (task₁).cube.cellStride runs
        (fun u => Wiring.pinLayout (wired₁) u (ib u) (hb u) (sb u)) →
      ∀ (bank : Fin J₁ → ℕ → Bool) (j : Fin J₁),
        let absolute := fun i : Fin J₁ => (task₁).cube.cellBank+(cell (host i)).val*(task₁).cube.cellStride+
          (NativeDemands.destination N cell eid pid dir host live (task₁).p.privateGap (.inl i)).2
        let boxBase := fun i : Fin J₁ => siteBase N cell (cell (host i)) sid aux ⟨host i,rfl⟩
        ((sourceBundle absolute boxBase bank) j).delivered report₁ description
          (readings (runs (owner (cell (host j)).val)).history.val.2.2) := by
  intro N cell host dir live cells sites cables ports levels keyWidth field σ _ aux sid eid pid F₂ x before placed owner runs
    ib hb sb tables pl pp lp physical ids fit image placement placeFit returning bank j absolute boxBase
  have coordinate := NativeDemands.placed_destination N cell eid pid dir host live (task₁).p.privateGap aux sid F₂ x
    (initial₁).frame (origin₁) before placed physical ids fit (fun _ => rfl) image placement placeFit (.inl j)
  change pp j.val=((cell (host j)).val,(NativeDemands.destination N cell eid pid dir host live (task₁).p.privateGap (.inl j)).2) at coordinate
  have heard := cal.frozenSites_received_original grid qpos position chart reader chargeFit later same pin wire pp lp owner runs
    ib hb sb returning boxBase bank j
  intro bit
  have value := heard bit
  change readings (runs (owner (pp j.val).1)).history.val.2.2
    ((task₁).cube.cellBank+(pp j.val).1*(task₁).cube.cellStride+(pp j.val).2+bit.val)=_ at value
  rw [coordinate] at value
  exact value

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarOriginalPrograms.lean
section

/-! # The actual private programs and address width of the selected calendar history -/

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
set_option maxHeartbeats 3600000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {schedule₀ : PackedHistoryCircuit.Normalized.SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales schedule₀ (cube.pred+1) extra}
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
local_atom "J₁" => (EnrichedOuter.fan (e:=paid) schedule₀)^T₁*tiles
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
local_atom "task₁" => cal.frozenTask grid qpos position chart reader chargeFit

open GeometryAdviceRate TeamContraction.JointHeader Cube.Physical Packing.BottomReports DiagonalTallyCellReports
open CellEntries Shortening Shortening.Adaptive BorderVNP.Epoch.Round Diagonal.ExternalSew.RowTrace
attribute [local instance] portFintype

local_atom "blank" => TimedProcessor.scaleData (signedProgram (cube.cubeID paid)).program
  (siteLibrary SparseExterior.driver) (fun _ : Fin 8 => some false) (geo₁) (fun _ _ => 0) (fun _ _ => 0)
  (fun _ _ => false) (fun _ _ _ => false)
local_atom "P₁" => (withStartup (signedBody (cube.cubeID paid))).program
local_atom "nameSite" => (Fintype.equivFin (cal.frozenWitness.routedFine position).Site).toEmbedding
local_atom "nameEdge" => (Fintype.equivFin (cal.frozenWitness.routedFine position).Edge).toEmbedding
local_atom "namePort" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local_atom "data₁" => cal.frozenSites grid qpos position chart reader chargeFit
local_atom "t₁" => (located₁).raw.reserve ceiling₁
local_atom "external₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local_atom "wired₁" => wiringWith (prog₁) (P₁) (data₁) (pins₁) (ℓ₁) (l+1) (ec₁) (geo₁).fits

local_atom "tag" => ParseTable.signedLiteralCode (s:=size₁) ord
local_atom "channels" => (groupedGridRows (tape₁) axes d₁ (order₁) position copies₁).edge
local_atom "groups" => (Equiv.refl (Fin tiles)).toEmbedding
local_atom "orderJ" => finProdFinEquiv.symm.trans
  ((Equiv.refl (Fin ((EnrichedOuter.fan (e:=paid) schedule₀)^T₁))).prodCongr (order₁))
local_atom "origin₁" => Allocation.dest
  ((initial₁).next+7*(dir₁).candidates) cap₁ (t₁).size (located₁).outputs w₁
local_atom "control₁" => RoutingOutputs.controlsBase (origin₁)
  (task₁).cube.cables (task₁).cube.cells (dir₁).entries ((dir₁).teams*(dir₁).sites)
local_atom "report₁" => DiagonalTallyAllocation.reportLayout (task₁).before (task₁).after
  (initial₁).frame (control₁) (task₁).p.parameters (task₁).p.siteWidth (task₁).p.bodyCap (task₁).cube.stop

local_atom "sourceBundle" => cal.frozenWitness.retainedBundle
  (copies:=copies₁) position (orderJ) tag nameSite nameEdge namePort channels groups

local_atom "plan₁" => cal.seed.choose
local_atom "x₁" => fun _ : Unit => false
local notation3 (prettyPrint := false) "seed₁[" v "]" => (plan₁).frozenLeaf (tape₁) (order₁) position
  cal.frozenWitness tag nameSite nameEdge namePort v x₁
local_atom "owners₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth schedule₀ (d₁+1) T₁+1))
local_atom "free₁" => (data₁).enrichedFree (prog₁) (P₁) (l+1) ec₁ ℓ₁
local notation3 (prettyPrint := false) "netAt[" v "," h "]" =>
  EnrichedTape.network (pins:=pins₁) (prog₁) (geo₁).fits position free₁ grid.count
    (plan₁).compiled.machine (seed₁[v]) rfl h
local notation3 (prettyPrint := false) "stageAt[" v "," h "]" => ((packHistory (seed₁[v]) (plan₁).compiled.machine.epoch T₁).term h).val
local notation3 (prettyPrint := false) "cellsAt[" v "," h "]" => fun site : (netAt[v,h]).Site =>
  owners₁ (reduceMove (EnrichedOuter.depth schedule₀ (d₁+1) T₁) ((stageAt[v,h]).route.origin site))
local notation3 (prettyPrint := false) "hostsAt[" v "," h "]" =>
  originalDescriptionRows (plan₁).compiled.machine (seed₁[v]) h dir₁ rfl (order₁)


open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs


local_atom "roundNames" => fun t i v => (RowTrace.seedNumber schedule₀ (d₁+1) t i v).val
local_atom "fullIDs" => cube.scalarNumber paid
local_atom "paidID" => fun z : paid.Entry => fullIDs (.inl z)
local_atom "seedIndex" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d₁))
local_atom "roundSites" => (plan₁).compiled.privateSiteRows seedIndex roundNames
local_atom "geoInput" => ((plan₁).execute (tape₁) order₁ position Unit).choose.eval x₁
local notation3 (prettyPrint := false) "births[" v "]" => Boundary.wiredSeedStatePrograms schedule₀ cal.frozenWitness
  position tag nameSite nameEdge namePort copies₁ v geoInput
local notation3 (prettyPrint := false) "prior[" v "," h "]" => (plan₁).compiled.machine.terminalPrivatePrograms
  roundSites paidID (seed₁[v]) (births[v]) h
local_atom "valid₁" =>
  (⟨grid.block_pos,grid.block_le.trans_eq grid.link_eq,GridHosts.gridRoom (wired₁) Fintype.card_pos⟩ :
    (fieldSewParams (wired₁) axes d₁).Valid)
local notation3 (prettyPrint := false) "stateAt[" v "," h "]" =>
  enrichedSewnPrograms (wired₁) axes d₁ (order₁) position grid.count (plan₁).compiled.machine (seed₁[v]) rfl
    (Packing.Inherited.Flat.portRows T₁ (privatePorts schedule₀ seedIndex T₁)) valid₁ h (prior[v,h])

/-- The true terminal programs after the chosen calendar history and exterior
sewing, with the installed native row and scalar numberings. -/
noncomputable abbrev SignedCalendarAt.frozenSitesOriginalPrograms
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (history : (packHistory (seed₁[values]) (plan₁).compiled.machine.epoch T₁).Index) :
    Packing.Inherited.Site.Programs (netAt[values,history]) := stateAt[values,history]

/-- The entire cell word extent, including the actual local program sizes,
fits the signed machine word on every attained enriched calendar history. -/
theorem SignedCalendarAt.frozenSites_original_addressFit
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (history : (packHistory (seed₁[values]) (plan₁).compiled.machine.epoch T₁).Index) :
    let N := netAt[values,history]
    let cell := cellsAt[values,history]
    let states := cal.frozenSitesOriginalPrograms grid qpos position chart reader chargeFit values history
    ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (states v).program.size)+suppliedSize N cell c<2^w₁ := by
  intro N cell states
  let oldPort := Packing.Inherited.Flat.portRows T₁ (privatePorts schedule₀ seedIndex T₁)
  have measured := (plan₁).frozen_signed_packet_fields (tape₁) order₁ position cal.frozenWitness tag nameSite
    nameEdge namePort values x₁ roundNames paidID oldPort (wired₁) grid.count valid₁ owners₁ hm rfl history dir₁ grid.sites_pos
  have packet := grid.packet_inputs φ q adv c charge factor coeff cal.output (tape₁)
    (grid.template_directory (pins₁) (geo₁)).1 grid.link_eq.symm (order₁) position description grid.sites_pos
  have shortWord : 60*logWidth r₁ (l+1) ≤ w₁ := packet.2.1.2.2.2.1
  intro cellID
  exact ((measured.1 cellID).trans_lt grid.source_bounds.2).trans_le (Nat.pow_le_pow_right (by decide) shortWord)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarOriginalSiteRoom.lean
section

/-! # Native storage bounds of the actual original report at its final physical base -/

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
set_option maxHeartbeats 3600000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {schedule₀ : PackedHistoryCircuit.Normalized.SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales schedule₀ (cube.pred+1) extra}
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
local_atom "J₁" => (EnrichedOuter.fan (e:=paid) schedule₀)^T₁*tiles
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
local_atom "task₁" => cal.frozenTask grid qpos position chart reader chargeFit

open GeometryAdviceRate TeamContraction.JointHeader Cube.Physical Packing.BottomReports DiagonalTallyCellReports
open CellEntries Shortening Shortening.Adaptive BorderVNP.Epoch.Round Diagonal.ExternalSew.RowTrace
attribute [local instance] portFintype

local_atom "blank" => TimedProcessor.scaleData (signedProgram (cube.cubeID paid)).program
  (siteLibrary SparseExterior.driver) (fun _ : Fin 8 => some false) (geo₁) (fun _ _ => 0) (fun _ _ => 0)
  (fun _ _ => false) (fun _ _ _ => false)
local_atom "P₁" => (withStartup (signedBody (cube.cubeID paid))).program
local_atom "nameSite" => (Fintype.equivFin (cal.frozenWitness.routedFine position).Site).toEmbedding
local_atom "nameEdge" => (Fintype.equivFin (cal.frozenWitness.routedFine position).Edge).toEmbedding
local_atom "namePort" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local_atom "data₁" => cal.frozenSites grid qpos position chart reader chargeFit
local_atom "t₁" => (located₁).raw.reserve ceiling₁
local_atom "external₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local_atom "wired₁" => wiringWith (prog₁) (P₁) (data₁) (pins₁) (ℓ₁) (l+1) (ec₁) (geo₁).fits

local_atom "tag" => ParseTable.signedLiteralCode (s:=size₁) ord
local_atom "channels" => (groupedGridRows (tape₁) axes d₁ (order₁) position copies₁).edge
local_atom "groups" => (Equiv.refl (Fin tiles)).toEmbedding
local_atom "orderJ" => finProdFinEquiv.symm.trans
  ((Equiv.refl (Fin ((EnrichedOuter.fan (e:=paid) schedule₀)^T₁))).prodCongr (order₁))
local_atom "origin₁" => Allocation.dest
  ((initial₁).next+7*(dir₁).candidates) cap₁ (t₁).size (located₁).outputs w₁
local_atom "control₁" => RoutingOutputs.controlsBase (origin₁)
  (task₁).cube.cables (task₁).cube.cells (dir₁).entries ((dir₁).teams*(dir₁).sites)
local_atom "report₁" => DiagonalTallyAllocation.reportLayout (task₁).before (task₁).after
  (initial₁).frame (control₁) (task₁).p.parameters (task₁).p.siteWidth (task₁).p.bodyCap (task₁).cube.stop

local_atom "sourceBundle" => cal.frozenWitness.retainedBundle
  (copies:=copies₁) position (orderJ) tag nameSite nameEdge namePort channels groups

local_atom "plan₁" => cal.seed.choose
local_atom "x₁" => fun _ : Unit => false
local notation3 (prettyPrint := false) "seed₁[" v "]" => (plan₁).frozenLeaf (tape₁) (order₁) position
  cal.frozenWitness tag nameSite nameEdge namePort v x₁
local_atom "owners₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth schedule₀ (d₁+1) T₁+1))
local_atom "free₁" => (data₁).enrichedFree (prog₁) (P₁) (l+1) ec₁ ℓ₁
local notation3 (prettyPrint := false) "netAt[" v "," h "]" =>
  EnrichedTape.network (pins:=pins₁) (prog₁) (geo₁).fits position free₁ grid.count
    (plan₁).compiled.machine (seed₁[v]) rfl h
local notation3 (prettyPrint := false) "stageAt[" v "," h "]" => ((packHistory (seed₁[v]) (plan₁).compiled.machine.epoch T₁).term h).val
local notation3 (prettyPrint := false) "cellsAt[" v "," h "]" => fun site : (netAt[v,h]).Site =>
  owners₁ (reduceMove (EnrichedOuter.depth schedule₀ (d₁+1) T₁) ((stageAt[v,h]).route.origin site))
local notation3 (prettyPrint := false) "hostsAt[" v "," h "]" =>
  originalDescriptionRows (plan₁).compiled.machine (seed₁[v]) h dir₁ rfl (order₁)


open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs


local_atom "roundNames" => fun t i v => (RowTrace.seedNumber schedule₀ (d₁+1) t i v).val
local_atom "fullIDs" => cube.scalarNumber paid
local_atom "paidID" => fun z : paid.Entry => fullIDs (.inl z)
local_atom "seedIndex" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d₁))
local_atom "roundSites" => (plan₁).compiled.privateSiteRows seedIndex roundNames
local_atom "geoInput" => ((plan₁).execute (tape₁) order₁ position Unit).choose.eval x₁
local notation3 (prettyPrint := false) "births[" v "]" => Boundary.wiredSeedStatePrograms schedule₀ cal.frozenWitness
  position tag nameSite nameEdge namePort copies₁ v geoInput
local notation3 (prettyPrint := false) "prior[" v "," h "]" => (plan₁).compiled.machine.terminalPrivatePrograms
  roundSites paidID (seed₁[v]) (births[v]) h
local_atom "valid₁" =>
  (⟨grid.block_pos,grid.block_le.trans_eq grid.link_eq,GridHosts.gridRoom (wired₁) Fintype.card_pos⟩ :
    (fieldSewParams (wired₁) axes d₁).Valid)
local notation3 (prettyPrint := false) "stateAt[" v "," h "]" =>
  enrichedSewnPrograms (wired₁) axes d₁ (order₁) position grid.count (plan₁).compiled.machine (seed₁[v]) rfl
    (Packing.Inherited.Flat.portRows T₁ (privatePorts schedule₀ seedIndex T₁)) valid₁ h (prior[v,h])

/-- The marked report of an original verifier has room at its actual work base
on the selected physical history, with the native field, payload and address
ranges. The semantic value of the private work assignment is arbitrary. -/
theorem SignedCalendarAt.frozenSites_placed_siteRoom
    (headerWide : 8 ≤ header)
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (history : (packHistory (seed₁[values]) (plan₁).compiled.machine.epoch T₁).Index)
    (bank : Fin J₁ → ℕ → Bool) (j : Fin J₁) :
    let N := netAt[values,history]
    let cell := cellsAt[values,history]
    let host := hostsAt[values,history]
    let dir := dir₁
    let live := (Equiv.refl (FreeBlock (R₁) tiles)).toEmbedding
    let eid := FieldExport.mergedEdges (fieldSewParams (wired₁) axes d₁) valid₁ (stageAt[values,history]).rows.edge
    let pid := (finProdFinEquiv : FreeBlock (R₁) tiles ≃ Fin ((R₁+1)*tiles)).toEmbedding
    let sid := (stageAt[values,history]).rows.site
    let states := cal.frozenSitesOriginalPrograms grid qpos position chart reader chargeFit values history
    let aux := fun site : N.Site => (states site).program.size
    let absolute := fun i : Fin J₁ => (task₁).cube.cellBank+(cell (host i)).val*(task₁).cube.cellStride+
      (NativeDemands.destination N cell eid pid dir host live (task₁).p.privateGap (.inl i)).2
    let boxBase := fun i : Fin J₁ => siteBase N cell (cell (host i)) sid aux ⟨host i,rfl⟩
    ((sourceBundle absolute boxBase bank) j).SiteRoom report₁ w₁ description := by
  intro N cell host dir live eid pid sid states aux absolute boxBase
  have fit := cal.frozenSites_original_addressFit grid qpos position chart reader chargeFit values history
  have copiesPos : 0<copies₁ := by
    by_contra! bad
    have count := grid.count
    rw [Nat.eq_zero_of_le_zero bad,Nat.mul_zero] at count
    exact Nat.succ_ne_zero _ count.symm
  have widths := cal.frozenSites_report_shape grid qpos position chart reader chargeFit
  exact SeedPlan.frozenSigned_reportSiteRoom (prog₁) (geo₁).fits cal.frozenWitness position tag nameSite nameEdge
    namePort values (plan₁).compiled geoInput (seed₁[values]).property roundNames free₁ grid.count Sum.inl fullIDs
    valid₁ history cell fit copiesPos cal.length.replication headerWide grid.literalRanges.2.1
    (ParseTable.signedLiteralCode_bound ord) j (absolute j) (bank j) report₁ widths.1 widths.2

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarOwnedOriginal.lean
section

/-! # All original marked reports at the selected calendar's owned host return -/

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
set_option maxHeartbeats 1300000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {schedule₀ : PackedHistoryCircuit.Normalized.SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales schedule₀ (cube.pred+1) extra}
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
local_atom "J₁" => (EnrichedOuter.fan (e:=paid) schedule₀)^T₁*tiles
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
local_atom "task₁" => cal.frozenTask grid qpos position chart reader chargeFit

open GeometryAdviceRate TeamContraction.JointHeader Cube.Physical Packing.BottomReports DiagonalTallyCellReports
open CellEntries Shortening Shortening.Adaptive BorderVNP.Epoch.Round Diagonal.ExternalSew.RowTrace
attribute [local instance] portFintype

local_atom "blank" => TimedProcessor.scaleData (signedProgram (cube.cubeID paid)).program
  (siteLibrary SparseExterior.driver) (fun _ : Fin 8 => some false) (geo₁) (fun _ _ => 0) (fun _ _ => 0)
  (fun _ _ => false) (fun _ _ _ => false)
local_atom "P₁" => (withStartup (signedBody (cube.cubeID paid))).program
local_atom "nameSite" => (Fintype.equivFin (cal.frozenWitness.routedFine position).Site).toEmbedding
local_atom "nameEdge" => (Fintype.equivFin (cal.frozenWitness.routedFine position).Edge).toEmbedding
local_atom "namePort" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local_atom "data₁" => cal.frozenSites grid qpos position chart reader chargeFit
local_atom "t₁" => (located₁).raw.reserve ceiling₁
local_atom "external₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local_atom "wired₁" => wiringWith (prog₁) (P₁) (data₁) (pins₁) (ℓ₁) (l+1) (ec₁) (geo₁).fits

local_atom "tag" => ParseTable.signedLiteralCode (s:=size₁) ord
local_atom "channels" => (groupedGridRows (tape₁) axes d₁ (order₁) position copies₁).edge
local_atom "groups" => (Equiv.refl (Fin tiles)).toEmbedding
local_atom "orderJ" => finProdFinEquiv.symm.trans
  ((Equiv.refl (Fin ((EnrichedOuter.fan (e:=paid) schedule₀)^T₁))).prodCongr (order₁))
local_atom "origin₁" => Allocation.dest
  ((initial₁).next+7*(dir₁).candidates) cap₁ (t₁).size (located₁).outputs w₁
local_atom "control₁" => RoutingOutputs.controlsBase (origin₁)
  (task₁).cube.cables (task₁).cube.cells (dir₁).entries ((dir₁).teams*(dir₁).sites)
local_atom "report₁" => DiagonalTallyAllocation.reportLayout (task₁).before (task₁).after
  (initial₁).frame (control₁) (task₁).p.parameters (task₁).p.siteWidth (task₁).p.bodyCap (task₁).cube.stop

local_atom "sourceBundle" => cal.frozenWitness.retainedBundle
  (copies:=copies₁) position (orderJ) tag nameSite nameEdge namePort channels groups

local_atom "plan₁" => cal.seed.choose
local_atom "x₁" => fun _ : Unit => false
local notation3 (prettyPrint := false) "seed₁[" v "]" => (plan₁).frozenLeaf (tape₁) (order₁) position
  cal.frozenWitness tag nameSite nameEdge namePort v x₁
local_atom "owners₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth schedule₀ (d₁+1) T₁+1))
local_atom "free₁" => (data₁).enrichedFree (prog₁) (P₁) (l+1) ec₁ ℓ₁
local notation3 (prettyPrint := false) "netAt[" v "," h "]" =>
  EnrichedTape.network (pins:=pins₁) (prog₁) (geo₁).fits position free₁ grid.count
    (plan₁).compiled.machine (seed₁[v]) rfl h
local notation3 (prettyPrint := false) "stageAt[" v "," h "]" => ((packHistory (seed₁[v]) (plan₁).compiled.machine.epoch T₁).term h).val
local notation3 (prettyPrint := false) "cellsAt[" v "," h "]" => fun site : (netAt[v,h]).Site =>
  owners₁ (reduceMove (EnrichedOuter.depth schedule₀ (d₁+1) T₁) ((stageAt[v,h]).route.origin site))
local notation3 (prettyPrint := false) "hostsAt[" v "," h "]" =>
  originalDescriptionRows (plan₁).compiled.machine (seed₁[v]) h dir₁ rfl (order₁)


open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs


local_atom "valid₁" =>
  (⟨grid.block_pos,grid.block_le.trans_eq grid.link_eq,GridHosts.gridRoom (wired₁) Fintype.card_pos⟩ :
    (fieldSewParams (wired₁) axes d₁).Valid)
set_option maxHeartbeats 3000000 in
/-- The complete original-report input for a team's owned host scatter at the selected
calendar. Its receiving addresses and private accounting are computed on the same named
terminal as the installed geometry, including all field factors, fine uses and sidecars.
Applying `OriginalReportDelivery.hostImage` gives the membership-indexed delivered and
site-room callback for any actual owned and published control entry on this execution. -/
theorem SignedCalendarAt.frozenSites_owned_original
    (headerWide : 8 ≤ header)
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (history : (packHistory (seed₁[values]) (plan₁).compiled.machine.epoch T₁).Index)
    (later : Routing.WireLayout (R₁+1) (r₁) (ℓ₁)) (same : (layout₁).header=later.header)
    (pin : Fin pins₁ → Bool) (wire : Exterior (R₁) (r₁) (ℓ₁) → Bool) :
    let N := netAt[values,history]
    let cell := cellsAt[values,history]
    let host := hostsAt[values,history]
    let dir := dir₁
    let live := (Equiv.refl (FreeBlock (R₁) tiles)).toEmbedding
    let eid := FieldExport.mergedEdges (fieldSewParams (wired₁) axes d₁) valid₁ (stageAt[values,history]).rows.edge
    let pid := (finProdFinEquiv : FreeBlock (R₁) tiles ≃ Fin ((R₁+1)*tiles)).toEmbedding
    let sid := (stageAt[values,history]).rows.site
    let states := cal.frozenSitesOriginalPrograms grid qpos position chart reader chargeFit values history
    let aux := fun site : N.Site => (states site).program.size
    let absolute := fun i : Fin J₁ => (task₁).cube.cellBank+(cell (host i)).val*(task₁).cube.cellStride+
      (NativeDemands.destination N cell eid pid dir host live (task₁).p.privateGap (.inl i)).2
    let boxBase := fun i : Fin J₁ => siteBase N cell (cell (host i)) sid aux ⟨host i,rfl⟩
    let cells := Fintype.card (Cube D → Deck (EnrichedOuter.depth schedule₀ (d₁+1) T₁+1))
    let sites := (boundaryShape schedule₀ (d₁+1) T₁).sites
    let cables := (boundaryShape schedule₀ (d₁+1) T₁).edges+(fieldSewParams (wired₁) axes d₁).slots
    ∀ {levels keyWidth : ℕ} {σ : Type} [Fintype σ]
      (F₂ : Fields sites cables ((R₁+1)*tiles) cells levels keyWidth (w₁) σ) (x : σ → Bool)
      (before placed : ℕ → ℕ) (owner : ℕ → Fin (R₁+1)) (runs : Fin (R₁+1) → TeamHistory (w₁))
      (ib hb sb : Fin (R₁+1) → ℕ),
      let tables := bases origin₁ cables cells dir.entries
      let pl := privateLayout (initial₁).frame origin₁ cables cells dir.entries dir.description (task₁).p.privateGap
      let pp := Directory.ISA.placement placed tables.privatePairs
      let lp := Directory.ISA.placement placed tables.livePairs
      Represents N cell aux sid eid pid F₂ x → (∀ c, (F₂.cells c).val=c.val) →
      Image F₂ (sid ∘ host) (pid ∘ live ∘ finProdFinEquiv.symm) x origin₁ before →
      pl.Image before dir.entries placed → pl.Fits (w₁) before →
      ReturnedDelivery (wired₁) pin wire later dir pp lp owner (task₁).cube.cellBank (task₁).cube.cellStride runs
        (fun u => Wiring.pinLayout (wired₁) u (ib u) (hb u) (sb u)) →
      ∀ bank : Fin J₁ → ℕ → Bool, OriginalReportDelivery (task₁) dir N cell host owner (fun u => (runs u).history.val.2.2)
        report₁ (sourceBundle absolute boxBase bank) := by
  intro N cell host dir live eid pid sid states aux absolute boxBase cells sites cables levels keyWidth σ _
    F₂ x before placed owner runs ib hb sb tables pl pp lp rep ids image placement placeFit returning bank
  have fit := cal.frozenSites_original_addressFit grid qpos position chart reader chargeFit values history
  have span := cal.frozenSites_placement_extents grid qpos position chart reader chargeFit values history
  have globalRoom (c : Fin cells) : suppliedSize N cell c+(task₁).p.privateGap+dir.entries*dir.description ≤ (task₁).cube.cellStride :=
    (span.2 c).2.trans_eq span.1.symm
  have cellCount : cells=(task₁).cube.cells := by
    change Fintype.card (Cube D → Deck (EnrichedOuter.depth schedule₀ (d₁+1) T₁+1)) =
      CoverScale.sites (Cube D) (EnrichedOuter.depth schedule₀ (CoverScale.initialDepth (Cube D) r₁ (l+1)) T₁)
    rw [grid.depth_eq]
    rfl
  refine ⟨cellCount,?_,?_,?_,?_,?_⟩
  · exact cal.frozenSites_placed_original grid qpos position chart reader chargeFit values history later same pin wire
      aux sid eid pid F₂ x before placed owner runs ib hb sb rep ids fit image placement placeFit returning bank
  · intro c
    have enough := globalRoom c
    omega
  · intro j
    have bound := (NativeDemands.private_description_interval N cell eid pid dir host live (task₁).p.privateGap j).1
    change _ ≤ absolute j
    dsimp only [absolute]
    exact Nat.add_le_add_left ((Nat.le_add_right ..).trans bound) _
  · intro j
    have bound := (NativeDemands.private_description_interval N cell eid pid dir host live (task₁).p.privateGap j).2
    change absolute j+dir.description ≤ _
    dsimp only [absolute]
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (bound.trans (globalRoom _)) _
  · exact cal.frozenSites_placed_siteRoom grid qpos position chart reader chargeFit headerWide values history bank

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarScheduledOriginal.lean
section

/-! # All original marked reports at the selected calendar's owned host return -/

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
set_option maxHeartbeats 1300000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {schedule₀ : PackedHistoryCircuit.Normalized.SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales schedule₀ (cube.pred+1) extra}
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
local_atom "J₁" => (EnrichedOuter.fan (e:=paid) schedule₀)^T₁*tiles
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
local_atom "task₁" => cal.frozenTask grid qpos position chart reader chargeFit

open GeometryAdviceRate TeamContraction.JointHeader Cube.Physical Packing.BottomReports DiagonalTallyCellReports
open CellEntries Shortening Shortening.Adaptive BorderVNP.Epoch.Round Diagonal.ExternalSew.RowTrace
attribute [local instance] portFintype

local_atom "blank" => TimedProcessor.scaleData (signedProgram (cube.cubeID paid)).program
  (siteLibrary SparseExterior.driver) (fun _ : Fin 8 => some false) (geo₁) (fun _ _ => 0) (fun _ _ => 0)
  (fun _ _ => false) (fun _ _ _ => false)
local_atom "P₁" => (withStartup (signedBody (cube.cubeID paid))).program
local_atom "nameSite" => (Fintype.equivFin (cal.frozenWitness.routedFine position).Site).toEmbedding
local_atom "nameEdge" => (Fintype.equivFin (cal.frozenWitness.routedFine position).Edge).toEmbedding
local_atom "namePort" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local_atom "data₁" => cal.frozenSites grid qpos position chart reader chargeFit
local_atom "t₁" => (located₁).raw.reserve ceiling₁
local_atom "external₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local_atom "wired₁" => wiringWith (prog₁) (P₁) (data₁) (pins₁) (ℓ₁) (l+1) (ec₁) (geo₁).fits

local_atom "tag" => ParseTable.signedLiteralCode (s:=size₁) ord
local_atom "channels" => (groupedGridRows (tape₁) axes d₁ (order₁) position copies₁).edge
local_atom "groups" => (Equiv.refl (Fin tiles)).toEmbedding
local_atom "orderJ" => finProdFinEquiv.symm.trans
  ((Equiv.refl (Fin ((EnrichedOuter.fan (e:=paid) schedule₀)^T₁))).prodCongr (order₁))
local_atom "origin₁" => Allocation.dest
  ((initial₁).next+7*(dir₁).candidates) cap₁ (t₁).size (located₁).outputs w₁
local_atom "control₁" => RoutingOutputs.controlsBase (origin₁)
  (task₁).cube.cables (task₁).cube.cells (dir₁).entries ((dir₁).teams*(dir₁).sites)
local_atom "report₁" => DiagonalTallyAllocation.reportLayout (task₁).before (task₁).after
  (initial₁).frame (control₁) (task₁).p.parameters (task₁).p.siteWidth (task₁).p.bodyCap (task₁).cube.stop

local_atom "sourceBundle" => cal.frozenWitness.retainedBundle
  (copies:=copies₁) position (orderJ) tag nameSite nameEdge namePort channels groups

local_atom "plan₁" => cal.seed.choose
local_atom "x₁" => fun _ : Unit => false
local notation3 (prettyPrint := false) "seed₁[" v "]" => (plan₁).frozenLeaf (tape₁) (order₁) position
  cal.frozenWitness tag nameSite nameEdge namePort v x₁
local_atom "owners₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth schedule₀ (d₁+1) T₁+1))
local_atom "free₁" => (data₁).enrichedFree (prog₁) (P₁) (l+1) ec₁ ℓ₁
local notation3 (prettyPrint := false) "netAt[" v "," h "]" =>
  EnrichedTape.network (pins:=pins₁) (prog₁) (geo₁).fits position free₁ grid.count
    (plan₁).compiled.machine (seed₁[v]) rfl h
local notation3 (prettyPrint := false) "stageAt[" v "," h "]" => ((packHistory (seed₁[v]) (plan₁).compiled.machine.epoch T₁).term h).val
local notation3 (prettyPrint := false) "cellsAt[" v "," h "]" => fun site : (netAt[v,h]).Site =>
  owners₁ (reduceMove (EnrichedOuter.depth schedule₀ (d₁+1) T₁) ((stageAt[v,h]).route.origin site))
local notation3 (prettyPrint := false) "hostsAt[" v "," h "]" =>
  originalDescriptionRows (plan₁).compiled.machine (seed₁[v]) h dir₁ rfl (order₁)


open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs


local_atom "valid₁" =>
  (⟨grid.block_pos,grid.block_le.trans_eq grid.link_eq,GridHosts.gridRoom (wired₁) Fintype.card_pos⟩ :
    (fieldSewParams (wired₁) axes d₁).Valid)
set_option maxHeartbeats 3800000 in
/-- The original marked reports are delivered to the scheduled receiving bank.
Only the coordinates at the actual original entries of the returned directory
are used. The frame's private and live placement functions remain its own. -/
theorem SignedCalendarAt.frozenSites_scheduled_original
    (headerWide : 8 ≤ header)
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (history : (packHistory (seed₁[values]) (plan₁).compiled.machine.epoch T₁).Index)
    (later : Routing.WireLayout (R₁+1) (r₁) (ℓ₁)) (same : (layout₁).header=later.header)
    (pin : Fin pins₁ → Bool) (wire : Exterior (R₁) (r₁) (ℓ₁) → Bool) :
    let N := netAt[values,history]
    let cell := cellsAt[values,history]
    let host := hostsAt[values,history]
    let dir := dir₁
    let live := (Equiv.refl (FreeBlock (R₁) tiles)).toEmbedding
    let eid := FieldExport.mergedEdges (fieldSewParams (wired₁) axes d₁) valid₁ (stageAt[values,history]).rows.edge
    let pid := (finProdFinEquiv : FreeBlock (R₁) tiles ≃ Fin ((R₁+1)*tiles)).toEmbedding
    let sid := (stageAt[values,history]).rows.site
    let states := cal.frozenSitesOriginalPrograms grid qpos position chart reader chargeFit values history
    let aux := fun site : N.Site => (states site).program.size
    let absolute := fun i : Fin J₁ => (task₁).cube.cellBank+(cell (host i)).val*(task₁).cube.cellStride+
      (NativeDemands.destination N cell eid pid dir host live (task₁).p.privateGap (.inl i)).2
    let boxBase := fun i : Fin J₁ => siteBase N cell (cell (host i)) sid aux ⟨host i,rfl⟩
    ∀ (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R₁+1)) (runs : Fin (R₁+1) → TeamHistory (w₁))
      (ib hb sb : Fin (R₁+1) → ℕ),
      (∀ j : Fin dir.entries, pp j.val=((cell (host j)).val,
        (NativeDemands.destination N cell eid pid dir host live (task₁).p.privateGap (.inl j)).2)) →
      ReturnedDelivery (wired₁) pin wire later dir pp lp owner (task₁).cube.cellBank (task₁).cube.cellStride runs
        (fun u => Wiring.pinLayout (wired₁) u (ib u) (hb u) (sb u)) →
      ∀ bank : Fin J₁ → ℕ → Bool, OriginalReportDelivery (task₁) dir N cell host owner (fun u => (runs u).history.val.2.2)
        report₁ (sourceBundle absolute boxBase bank) := by
  intro N cell host dir live eid pid sid states aux absolute boxBase pp lp owner runs ib hb sb coordinate returning bank
  let cells := Fintype.card (Cube D → Deck (EnrichedOuter.depth schedule₀ (d₁+1) T₁+1))
  have span := cal.frozenSites_placement_extents grid qpos position chart reader chargeFit values history
  have globalRoom (c : Fin cells) : suppliedSize N cell c+(task₁).p.privateGap+dir.entries*dir.description ≤ (task₁).cube.cellStride :=
    (span.2 c).2.trans_eq span.1.symm
  have cellCount : cells=(task₁).cube.cells := by
    change Fintype.card (Cube D → Deck (EnrichedOuter.depth schedule₀ (d₁+1) T₁+1)) =
      CoverScale.sites (Cube D) (EnrichedOuter.depth schedule₀ (CoverScale.initialDepth (Cube D) r₁ (l+1)) T₁)
    rw [grid.depth_eq]
    rfl
  refine ⟨cellCount,?_,?_,?_,?_,?_⟩
  · intro j bit
    have heard := cal.frozenSites_received_original grid qpos position chart reader chargeFit later same pin wire
      pp lp owner runs ib hb sb returning boxBase bank j bit
    change readings (runs (owner (pp j.val).1)).history.val.2.2
      ((task₁).cube.cellBank+(pp j.val).1*(task₁).cube.cellStride+(pp j.val).2+bit.val)=_ at heard
    rw [coordinate j] at heard
    exact heard
  · intro c
    have enough := globalRoom c
    omega
  · intro j
    have bound := (NativeDemands.private_description_interval N cell eid pid dir host live (task₁).p.privateGap j).1
    change _ ≤ absolute j
    dsimp only [absolute]
    exact Nat.add_le_add_left ((Nat.le_add_right ..).trans bound) _
  · intro j
    have bound := (NativeDemands.private_description_interval N cell eid pid dir host live (task₁).p.privateGap j).2
    change absolute j+dir.description ≤ _
    dsimp only [absolute]
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (bound.trans (globalRoom _)) _
  · exact cal.frozenSites_placed_siteRoom grid qpos position chart reader chargeFit headerWide values history bank

set_option maxHeartbeats 3800000 in
/-- The same marked bytes at the equal planner arena's own bank, stride and
private gap, using the physical layout's original host and box base. -/
theorem SignedCalendarAt.frozenSites_scheduled_original_atTask
    (target : SignedTaskArena.Layout) (aligned : target=task₁)
    (headerWide : 8 ≤ header)
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (history : (packHistory (seed₁[values]) (plan₁).compiled.machine.epoch T₁).Index)
    (later : Routing.WireLayout (R₁+1) (r₁) (ℓ₁)) (same : (layout₁).header=later.header)
    (pin : Fin pins₁ → Bool) (wire : Exterior (R₁) (r₁) (ℓ₁) → Bool) :
    let N := netAt[values,history]
    let cell := cellsAt[values,history]
    let host := hostsAt[values,history]
    let dir := dir₁
    let live := (Equiv.refl (FreeBlock (R₁) tiles)).toEmbedding
    let eid := FieldExport.mergedEdges (fieldSewParams (wired₁) axes d₁) valid₁ (stageAt[values,history]).rows.edge
    let pid := (finProdFinEquiv : FreeBlock (R₁) tiles ≃ Fin ((R₁+1)*tiles)).toEmbedding
    let sid := (stageAt[values,history]).rows.site
    let states := cal.frozenSitesOriginalPrograms grid qpos position chart reader chargeFit values history
    let aux := fun site : N.Site => (states site).program.size
    let absolute := fun i : Fin J₁ => target.cube.cellBank+(cell (host i)).val*target.cube.cellStride+
      (NativeDemands.destination N cell eid pid dir host live target.p.privateGap (.inl i)).2
    let boxBase := fun i : Fin J₁ => siteBase N cell (cell (host i)) sid aux ⟨host i,rfl⟩
    ∀ (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R₁+1)) (runs : Fin (R₁+1) → TeamHistory (w₁))
      (ib hb sb : Fin (R₁+1) → ℕ),
      (∀ j : Fin dir.entries, pp j.val=((cell (host j)).val,
        (NativeDemands.destination N cell eid pid dir host live target.p.privateGap (.inl j)).2)) →
      ReturnedDelivery (wired₁) pin wire later dir pp lp owner target.cube.cellBank target.cube.cellStride runs
        (fun u => Wiring.pinLayout (wired₁) u (ib u) (hb u) (sb u)) →
      ∀ bank : Fin J₁ → ℕ → Bool, OriginalReportDelivery target dir N cell host owner (fun u => (runs u).history.val.2.2)
        report₁ (sourceBundle absolute boxBase bank) := by
  subst target
  exact cal.frozenSites_scheduled_original grid qpos position chart reader chargeFit headerWide values history
    later same pin wire

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarReportGeometryRep.lean
section

/-! # Representation of the selected report lookup fields on the original network -/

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
set_option maxHeartbeats 3600000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {schedule₀ : PackedHistoryCircuit.Normalized.SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales schedule₀ (cube.pred+1) extra}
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
local_atom "J₁" => (EnrichedOuter.fan (e:=paid) schedule₀)^T₁*tiles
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
local_atom "task₁" => cal.frozenTask grid qpos position chart reader chargeFit

open GeometryAdviceRate TeamContraction.JointHeader Cube.Physical Packing.BottomReports DiagonalTallyCellReports
open CellEntries Shortening Shortening.Adaptive BorderVNP.Epoch.Round Diagonal.ExternalSew.RowTrace
attribute [local instance] portFintype

local_atom "blank" => TimedProcessor.scaleData (signedProgram (cube.cubeID paid)).program
  (siteLibrary SparseExterior.driver) (fun _ : Fin 8 => some false) (geo₁) (fun _ _ => 0) (fun _ _ => 0)
  (fun _ _ => false) (fun _ _ _ => false)
local_atom "P₁" => (withStartup (signedBody (cube.cubeID paid))).program
local_atom "nameSite" => (Fintype.equivFin (cal.frozenWitness.routedFine position).Site).toEmbedding
local_atom "nameEdge" => (Fintype.equivFin (cal.frozenWitness.routedFine position).Edge).toEmbedding
local_atom "namePort" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local_atom "data₁" => cal.frozenSites grid qpos position chart reader chargeFit
local_atom "t₁" => (located₁).raw.reserve ceiling₁
local_atom "external₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local_atom "wired₁" => wiringWith (prog₁) (P₁) (data₁) (pins₁) (ℓ₁) (l+1) (ec₁) (geo₁).fits

local_atom "tag" => ParseTable.signedLiteralCode (s:=size₁) ord
local_atom "channels" => (groupedGridRows (tape₁) axes d₁ (order₁) position copies₁).edge
local_atom "groups" => (Equiv.refl (Fin tiles)).toEmbedding
local_atom "orderJ" => finProdFinEquiv.symm.trans
  ((Equiv.refl (Fin ((EnrichedOuter.fan (e:=paid) schedule₀)^T₁))).prodCongr (order₁))
local_atom "origin₁" => Allocation.dest
  ((initial₁).next+7*(dir₁).candidates) cap₁ (t₁).size (located₁).outputs w₁
local_atom "control₁" => RoutingOutputs.controlsBase (origin₁)
  (task₁).cube.cables (task₁).cube.cells (dir₁).entries ((dir₁).teams*(dir₁).sites)
local_atom "report₁" => DiagonalTallyAllocation.reportLayout (task₁).before (task₁).after
  (initial₁).frame (control₁) (task₁).p.parameters (task₁).p.siteWidth (task₁).p.bodyCap (task₁).cube.stop

local_atom "sourceBundle" => cal.frozenWitness.retainedBundle
  (copies:=copies₁) position (orderJ) tag nameSite nameEdge namePort channels groups

local_atom "plan₁" => cal.seed.choose
local_atom "x₁" => fun _ : Unit => false
local notation3 (prettyPrint := false) "seed₁[" v "]" => (plan₁).frozenLeaf (tape₁) (order₁) position
  cal.frozenWitness tag nameSite nameEdge namePort v x₁
local_atom "owners₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth schedule₀ (d₁+1) T₁+1))
local_atom "free₁" => (data₁).enrichedFree (prog₁) (P₁) (l+1) ec₁ ℓ₁
local notation3 (prettyPrint := false) "netAt[" v "," h "]" =>
  EnrichedTape.network (pins:=pins₁) (prog₁) (geo₁).fits position free₁ grid.count
    (plan₁).compiled.machine (seed₁[v]) rfl h
local notation3 (prettyPrint := false) "stageAt[" v "," h "]" => ((packHistory (seed₁[v]) (plan₁).compiled.machine.epoch T₁).term h).val
local notation3 (prettyPrint := false) "cellsAt[" v "," h "]" => fun site : (netAt[v,h]).Site =>
  owners₁ (reduceMove (EnrichedOuter.depth schedule₀ (d₁+1) T₁) ((stageAt[v,h]).route.origin site))
local notation3 (prettyPrint := false) "hostsAt[" v "," h "]" =>
  originalDescriptionRows (plan₁).compiled.machine (seed₁[v]) h dir₁ rfl (order₁)


open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs


local_atom "roundNames" => fun t i v => (RowTrace.seedNumber schedule₀ (d₁+1) t i v).val
local_atom "fullIDs" => cube.scalarNumber paid
local_atom "paidID" => fun z : paid.Entry => fullIDs (.inl z)
local_atom "seedIndex" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d₁))
local_atom "roundSites" => (plan₁).compiled.privateSiteRows seedIndex roundNames
local_atom "geoInput" => ((plan₁).execute (tape₁) order₁ position Unit).choose.eval x₁
local notation3 (prettyPrint := false) "births[" v "]" => Boundary.wiredSeedStatePrograms schedule₀ cal.frozenWitness
  position tag nameSite nameEdge namePort copies₁ v geoInput
local notation3 (prettyPrint := false) "prior[" v "," h "]" => (plan₁).compiled.machine.terminalPrivatePrograms
  roundSites paidID (seed₁[v]) (births[v]) h
local_atom "valid₁" =>
  (⟨grid.block_pos,grid.block_le.trans_eq grid.link_eq,GridHosts.gridRoom (wired₁) Fintype.card_pos⟩ :
    (fieldSewParams (wired₁) axes d₁).Valid)
local notation3 (prettyPrint := false) "stateAt[" v "," h "]" =>
  enrichedSewnPrograms (wired₁) axes d₁ (order₁) position grid.count (plan₁).compiled.machine (seed₁[v]) rfl
    (Packing.Inherited.Flat.portRows T₁ (privatePorts schedule₀ seedIndex T₁)) valid₁ h (prior[v,h])

/-- The issued field represents the original enriched terminal at every native
site, cable, port and receiving cell, and retains the actual numbered cells. -/
theorem SignedCalendarAt.frozenReportGeometry_rep
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (history : (packHistory (seed₁[values]) (plan₁).compiled.machine.epoch T₁).Index) :
    let N := netAt[values,history]
    let states := cal.frozenSitesOriginalPrograms grid qpos position chart reader chargeFit values history
    let eid := FieldExport.mergedEdges (fieldSewParams (wired₁) axes d₁) valid₁ (stageAt[values,history]).rows.edge
    let pid := (finProdFinEquiv : FreeBlock (R₁) tiles ≃ Fin ((R₁+1)*tiles)).toEmbedding
    let rep := cal.frozenReportGeometry grid qpos position chart reader chargeFit values history
    Represents N (cellsAt[values,history]) (fun v => (states v).program.size) (stageAt[values,history]).rows.site eid pid
        rep.1 rep.2 ∧ ∀ c, (rep.1.cells c).val=c.val := by
  intro N states eid pid rep
  let plan := plan₁
  let wr := cal.seed.choose_spec.choose
  let fit := cal.seed.choose_spec.choose_spec
  let widths := fun i => Fintype.card (Machine.Guess schedule₀ (d₁+1) (fun _ _ => 60*logWidth r₁ (l+1)) i)
  let slots := fun i => Fintype.equivFin (Machine.Guess schedule₀ (d₁+1) (fun _ _ => 60*logWidth r₁ (l+1)) i)
  let input := cal.frozenPacketInputs grid position
  let small := (input grid.sites_pos).2.1
  let sourceBounds := grid.source_bounds
  refine ⟨?_,fun _ => rfl⟩
  exact plan.frozen_issued_enriched_rep (tape₁) (order₁) position cal.frozenWitness tag nameSite nameEdge namePort
    values x₁ wr hm roundNames paidID widths slots (plan.profile_order_fits widths slots) (wired₁) grid.count owners₁
    small.2.2.2.2.2 (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self _) small.2.2.2.2.1)) grid.block_pos
    (grid.block_le.trans_eq grid.link_eq) sourceBounds.1 small.2.2.2.1 sourceBounds.2 fit.2.2.2.1 history rfl

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenCutHeader.lean
section

/-! # The source report and fragment header of an attained frozen opening -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM FiniteEvaluator DiagonalTallyCellReports DiagonalTallyAllocation TeamContraction
open TeamContraction.JointHeader SignedTaskArena ScheduleClock

variable {w team base ctl offsets live ports bundles b raw reserve axes groups cap width : ℕ}
    (sa : SignedTaskArena.Layout) (owner : Fin bundles → Fin sa.cube.cells)
    (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bank : Bank w} {entry : Memory w}
    {layout : ReportLayout} {cells : List (ReportCell layout)} {cursor : ReportCursor} {description : ℕ}
local_atom "H" => sa.openInputs team base offsets ctl live ports bundles b owner header

/-- Read the allocator's report cursor and all six fragment operands directly
on the true control and report memories. Only three original size words come
from outside the attained opening's receipt. -/
theorem ReportArgumentCut.header_on_frozen_control (opened : Returns controls pub mac bank entry)
    (report : Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    {source : ReportAssignments cells} (cut : ReportArgumentCut report source cursor description)
    {claimed : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width}
    (copied : HeaderSeed sa claimed pub raw team entry)
    {supplied : Fin sa.cube.cells → ℕ} {initial : ℕ → ℕ}
    (frozen : FrozenControlEntry sa H base (pub 0).val ctl offsets w supplied initial (readings entry))
    (room : ctl+37 ≤ sa.cube.header.header) (control : layout.control=ctl)
    {bl : CellBanks.Layout} (alloc : ReportAllocation sa.before sa.after bl layout cells sa.after.reportCursor)
    (bankAt : bl.bankStart=sa.cube.cellBank)
    (cables : readings entry (base+7)=sa.cube.cables) (rows : readings entry (base+9) ≤ sa.cube.maxRows)
    (cellCount : readings entry (base+11)=sa.cube.cells) :
    ∃ actual : ReportArgumentCut report source sa.after.reportCursor description, actual.argument=cut.argument ∧
      let out := readings report.val.2.2
      (FragmentRows.Layout.fromFrame (pub 0).val out).Fits w out ∧ out ((pub 0).val+92)=ctl ∧
        (∀ j : Fin 37, out (ctl+j.val)=sa.controls j.val) ∧ (FragmentRows.Layout.fromFrame (pub 0).val out).host.count=sa.cube.cables ∧
        out ((pub 0).val+9) ≤ sa.cube.maxRows ∧ out ((pub 0).val+11)=sa.cube.cells := by
  have baseEq := frozen.frame
  subst base
  obtain rfl := physical_report_cursor sa owner header opened cut.seed copied frozen.ready frozen.placement
    frozen.frameEnd room control frozen.controls
  have limit := sa.open_table_order.1
  have fixedFrame := frozen.frameEnd
  have beforeBank : ctl+37 ≤ sa.cube.cellBank := room.trans limit
  have chartFrame := cut.seed.framePointer
  have image := ((OpenSuffix.run _ frozen.ready).sound opened.property).2
  have keep (j : ℕ) (low : j<sa.cube.cellBank) (n35 : j≠(pub 0).val+35) (n90 : j≠(pub 0).val+90) :
      readings report.val.2.2 j=readings entry j := by
    have kept := report_return_before_cells cut.seed alloc report (x:=j) (bankAt ▸ low) (chartFrame ▸ n35)
    exact (congrArg Fin.val kept).trans ((congrFun image j).trans (sa.open_image_low owner header frozen.placement j low n90))
  refine ⟨cut,rfl,cut.fragment_fit,(keep _ (by omega) (by omega) (by omega)).trans frozen.controlWord,fun i => ?_,
    (keep _ (by omega) (by omega) (by omega)).trans cables,(keep _ (by omega) (by omega) (by omega)).trans_le rows,
    (keep _ (by omega) (by omega) (by omega)).trans cellCount⟩
  have := i.isLt
  exact (keep _ (by omega) (by omega) (by omega)).trans (frozen.controls i)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end
