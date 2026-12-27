-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
import OAI.Porting.LocalNotation
import OAI.Porting.Calendar
import OAI.Computability.BorderVNP.DiagonalSlottedReturnedReport
import OAI.Computability.BorderVNP.DiagonalCalendarSuppliedOnOriginalReports
import OAI.Computability.BorderVNP.DiagonalCalendarStoredReportFactsAtOriginalInputs
import OAI.Computability.BorderVNP.DiagonalOriginalStoredReportShape
import OAI.Computability.BorderVNP.DiagonalSourceReportVisitWords
import OAI.Computability.BorderVNP.DiagonalOriginalStoredPacketValue

set_option cleanup.letToHave false

/-! # The entire original reported call, with its original issued and saved facts -/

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

variable (oper : FrozenExecutionAt cube b φ q adv c charge header (hm:=hm) (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

variable [Fact (8 ≤ header)]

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

local_atom "copies₁" => TeamScales.width (l+1) scales.α

open Lean Meta Elab Term in
private def originalStoredFamilyType (coordinates issuer placement : Expr) : MetaM Expr := do
  forallBoundedTelescope (← inferType coordinates) (some 2) fun fields signature => do
    unless fields.size == 2 do throwError "the original cal field or team is missing"
    let f := fields[0]!
    let u := fields[1]!
    let history := mkProj ``Sigma 0 (mkProj ``Sigma 1 f)
    let data ← SignedCalendarAt.originalStoredSiteIndices issuer f u (mkApp placement history)
    let fixed := #[(`owner, data.owner), (`Index, data.indexType), (`index, data.index),
      (`want, data.want), (`tags, data.tags), (`rows, data.rows), (`directory, data.directory)]
    let point ← SignedCalendarAt.originalStoredReportTypeAt signature fixed
    mkForallFVars fields point

open Lean Meta Elab Term in
local elab "typeOfStoredOriginalReports%" coordinates:term:max issuer:term:max placement:term:max : term => do
  let read (s : Term) := elabTerm s none
  originalStoredFamilyType (← read coordinates) (← read issuer) (← read placement)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
set_option cleanup.letToHave false in
calendar_def SignedCalendarAt.StoredReportsAtOriginalInputs
    "One family of actual reported calls on the original decoded fields and teams.
The certified report carries its declaration, original row data, retained seed,
issued native call, owner table, logical reads, and original saved placement.
The source parameters of each report stay bundled with that report." := fun
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (reports : ∀ i hist claim raw allowed,
      cal.LookupReportsAt oper qpos position chart reader chargeFit values h i hist claim raw allowed) =>
  typeOfStoredOriginalReports%
    (cal.storedReportFactsAtOriginalInputs.{0} oper qpos position chart reader chargeFit values h reports)
    (cal.suppliedOnOriginalReports oper qpos position chart reader chargeFit values h reports)
    (cal.frozenOriginalPlacement_iff oper.grid qpos position chart reader chargeFit values)

end Diagonal

end BorderVNP
end Computability
end OAI
