-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.DiagonalCalendarPairCapacity
import OAI.Computability.BorderVNP.DiagonalRoutedHostAtPacket
import OAI.Computability.BorderVNP.DiagonalPinnedIssuedReportFrame
import OAI.Computability.BorderVNP.DiagonalRoutedOriginalOwnerWords
import OAI.Computability.BorderVNP.DiagonalSelectedSupportedValueRewrite
import OAI.Computability.BorderVNP.DiagonalCalendarCheckedOperation
import OAI.Computability.BorderVNP.DiagonalRecoveredBootVisitCharges
import OAI.Computability.BorderVNP.DiagonalCalendarMeanPairCapacity
import OAI.Computability.BorderVNP.DiagonalReferenceDeclaredGroup
import OAI.Computability.BorderVNP.DiagonalSignedReceivedSupplyRoom
import OAI.Computability.BorderVNP.DiagonalSignedCountWordRoom
import OAI.Computability.BorderVNP.DiagonalRoutedSourceReports
import OAI.Computability.BorderVNP.DiagonalCanonicalReportDirectory
import OAI.Computability.BorderVNP.PackedRetainedSiteReportUse
import OAI.Computability.BorderVNP.DiagonalSignedDictionaryRoom
import OAI.Computability.BorderVNP.DiagonalFrozenSignedTask
import OAI.Computability.BorderVNP.PackedInheritedWorkOuter
import OAI.Computability.BorderVNP.PackedDeckEnergyRun
import OAI.Computability.BorderVNP.CubeRouteCalibratedTable
import OAI.Computability.BorderVNP.DiagonalRoutedProposalGeometry

set_option Elab.async true

-- OAI/Computability/BorderVNP/DiagonalCalendarCandidatePackets.lean
section

/-! # The original guarded column on the attained native candidate plan -/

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
set_option cleanup.letToHave false
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option synthInstance.maxSize 4000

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
local_atom "plan₁" => cal.seed.choose
local_atom "W₁" => cal.frozenWitness
local_atom "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local_atom "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local_atom "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local_atom "number₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local_atom "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local_atom "x₁" => fun _ : Unit => false

local_atom "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local_atom "selectedSites" => cal.frozenSites grid qpos position chart reader chargeFit
local_atom "table₁" => (located₁).raw.reserve ceiling₁
local_atom "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local_atom "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local_atom "fresh₁" => (initial₁).next+7*(directory₁).candidates
local_atom "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local_atom "P₁" => (signedProgram (cube.cubeID paid)).program
local_atom "free₁" => (selectedSites).enrichedFree prog₁ P₁ (l+1) ec₁ ℓ₁
local_atom "geoSeed" => ((plan₁).execute tape₁ order₁ position Unit).choose
local_atom "widths₁" => fun i =>
  Fintype.card (Machine.Guess S (d₁+1) (fun _ _ => 60*logWidth r₁ (l+1)) i)
local_atom "slots₁" => fun i =>
  Fintype.equivFin (Machine.Guess S (d₁+1) (fun _ _ => 60*logWidth r₁ (l+1)) i)
local_atom "fit₁" => (plan₁).profile_order_fits widths₁ slots₁
local_atom "arenaBase" =>
  Allocation.stop ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁ w₁
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit

local_atom "addresses" => reader.deployedReferenceAddresses initial₁ selectedTask directory₁
  (adviceOffsetWith prog₁ r₁ 32 64 w₁ (l+1)) outside₁ fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local_atom "hold₁" => cal.frozenRouteBlock chart reader chargeFit
local_atom "boots₁" => cal.frozenSites_boots grid qpos position chart reader chargeFit hold₁
local_atom "bounds₁" => cal.frozenSpliceBounds grid
local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local notation3 (prettyPrint := false) "codec(" v ")" => ((plan₁).compiled.machine.nativeCode (leaf(v))
   geoSeed x₁ rfl widths₁ slots₁ fit₁).toEmbedding.trans (Function.Embedding.subtype _)
local_atom "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local_atom "numberIDs" => (Fintype.equivFin identifiers).toEmbedding.trans Fin.valEmbedding
local_atom "qdim" => pairedTableParameters (l+1) size₁+Fintype.card identifiers
local notation3 (prettyPrint := false) "fullPin" h => (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode h

local_atom "qp" => Fintype.card (Board.Physical (pairedTableParameters (l+1) size₁)
  (budget₁+6) w₁ (paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width))
local_atom "gp" => Fintype.card (Guess (Fin (pairedTableParameters (l+1) size₁)) reader.gridRank
  (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))

local notation3 (prettyPrint := false) "realBoot" h:arg =>
  (cal.frozenSites_boots grid qpos position chart reader chargeFit (cal.frozenRouteBlock chart reader chargeFit)).2.choose (fullPin h)
local_atom "widthsAt" => Fintype.card identifiers

local_atom "wired₁" => CellEntries.SewnTape.wiring (regs:=64) (w:=w₁)
  (ec:=ec₁) (width:=w₁+1) prog₁ (geo₁).fits free₁ pins₁

/-- The packet condition at the native continuation and preparation of one
calendar column. Its completion and observed tally refer to the same candidate. -/
noncomputable abbrev SignedCalendarAt.CandidateGuardedPackets
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁)) (entries : history(values) → ℕ)
    (valid : ∀ (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool),
      cal.FrozenRouteChecks grid qpos position chart reader chargeFit values h entries i hist claim)
    (next : BootedPinStart.NativeNext (selectedTask).id (realBoot h) (selectedSites).limit.val) : Prop :=
    reader.GuardedPreparedColumn selectedTask initial₁ wired₁ (pub:=(selectedSites).publicWords)
      (regs:=(selectedSites).registers) (args:=addresses) (fullPin h) (realBoot h)
      (selectedSites).limit.val (selectedSites).burst.val le_rfl (fun z u => next z u) cap₁ (selectedTask).cube.header.d
      (selectedTask).cube.header.cap w₁
      (cal.frozenPreparationOnNativeNext grid qpos position chart reader chargeFit values h entries valid next).val

/-- The guarded packet lives on the original issued preparation of the exact
native continuation selected by the physical calls. -/
theorem SignedCalendarAt.frozenGuardedPacketsAtCandidateNext
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    {constraintDir : Packing.Directory.Layout} {ctl res nAxis groups cap wp wd digits outside publicCost localCost fee : ℕ}
    (feasible : (selectedTask).DeployedFeasiblePost initial₁ constraintDir ctl res nAxis groups cap w₁ qp gp reader.gates
      pins₁ r₁ wp wd digits outside publicCost localCost fee (R₁+1) (pairedTableParameters (l+1) size₁) widthsAt)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁)) (entries : history(values) → ℕ)
    (valid : ∀ (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool),
      cal.FrozenRouteChecks grid qpos position chart reader chargeFit values h entries i hist claim)
    (next : BootedPinStart.NativeNext (selectedTask).id (realBoot h) (selectedSites).limit.val) :
    cal.CandidateGuardedPackets grid qpos position chart reader chargeFit values h entries valid next := by
  let decoder := cal.frozenIssuedHistoryDecoder grid qpos position chart reader chargeFit values (fullPin h)
  let accepted := cal.frozenGuardedPacketsOnIssuedHistory grid qpos position chart reader chargeFit values feasible h
  unfold SignedCalendarAt.CandidateGuardedPackets
  apply reader.preparedPacketsAlong selectedTask initial₁ wired₁ (pub:=(selectedSites).publicWords)
    (regs:=(selectedSites).registers) (args:=addresses) (fullPin h) (realBoot h)
    (selectedSites).limit.val (selectedSites).burst.val le_rfl decoder accepted (fun z u => next z u)
  conv_lhs =>
    unfold SignedCalendarAt.frozenPreparationOnNativeNext SignedCalendarAt.frozenIssuedPreparationAtNext
    issued_preparation_value
  -- Recover the routed inverse already stored in the selected preparation.
  run_tac Lean.Elab.Tactic.withMainContext do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let some (_, lhs, rhs) ← Lean.Meta.matchEq? (← goal.getType) |
      throwError "expected the equality of the two preparations"
    let route (side : Lean.Expr) : Lean.MetaM Lean.Expr := do
      let value ← Lean.Meta.withReducible <| Lean.Meta.whnf side
      let source ← match value.consumeMData with
        | .proj ``Subtype 0 native => pure native
        | e =>
          unless e.getAppFn.isConstOf ``Subtype.val do
            throwError "expected the supported preparation value"
          pure e.appArg!
      let native ← Lean.Meta.withReducible <| Lean.Meta.whnf source
      unless native.getAppFn.isConstOf ``BootedPinStart.PreparedHistoryDecoder.supported do
        throwError "expected the supported history decoder"
      return native.appArg!
    let actual ← route lhs
    let .mvar requested ← route rhs | throwError "expected the undecided routed inverse"
    requested.assign actual
  rfl

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarClockReceipts.lean
section

/-! # The measured original and issued prefixes of the selected calendar -/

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

local_atom "addresses" => reader.deployedReferenceAddresses initial₁ selectedTask directory₁
  (adviceOffsetWith prog₁ r₁ 32 64 w₁ (l+1)) outside₁ fresh₁ cap₁ (table₁).size (located₁).outputs w₁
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

/-- The original signed boots of a live pin fit the given phase windows on every
supported exterior and every actual choice of a returning prefix. -/
noncomputable def SignedCalendarAt.FrozenClockAtPin (pin : Fin pins₁ → Bool) (cost : PhaseCharges) : Prop :=
  BootedPinStart.SupportedBootClock ((boots₁).2.choose pin) (selectedTask).id cost

/-- The original positive exterior and its returned prefix supply all physical
charges, including the data for each locally returning private call. -/
noncomputable def SignedCalendarAt.FrozenBareVisitCharges (pin : Fin pins₁ → Bool) : Prop :=
  BootedPinStart.AllBootChargedVisits ((boots₁).2.choose pin) (selectedTask).id selectedCost selectedTask initial₁
    (6+3*reader.gates+readerInputs) pins₁ qdim w₁ public₁ local₁ finish₁ read₁

set_option cleanup.letToHave false in
/-- Each restored physical tuple supplies the measured arguments, reader and
post-call runs at the very same team as its charged public prefix. -/
noncomputable def SignedCalendarAt.FrozenIssuedVisitCharges
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁)) (entries : history(values) → ℕ)
    (valid : ∀ (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool),
      CheckedRouteInputs (cal.frozenRoutedAt grid qpos position chart reader chargeFit values h i hist claim
        ((selectedTask).lookupFrame 0) (entries hist))) : Prop :=
  let B := (boots₁).2.choose (fullPin h)
  let routed := fun i hist claim =>
    cal.frozenRoutedInputs grid qpos position chart reader chargeFit values h entries valid i hist claim
  ∀ f, let z := BootedPinStart.routedBareTuple routed f
    ∀ u, PinStart.ChargedVisit (selectedTask).id (fun v => (B z.1 v).start) (fun v => (B z.1 v).used)
      selectedCost selectedTask initial₁ (6+3*reader.gates+readerInputs) pins₁ qdim w₁
      public₁ local₁ finish₁ read₁ z.2 u

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarBareClock.lean
section

/-! # Closing the actual calendar from charges on its original bare returns -/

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

set_option maxRecDepth 7000
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 4500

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


local_atom "plan₁" => cal.seed.choose
local_atom "W₁" => cal.frozenWitness
local_atom "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local_atom "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local_atom "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local_atom "number₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local_atom "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local_atom "x₁" => fun _ : Unit => false


open RoutingISA.Evaluator RoutingISA.CompactMachine CellMacro.Generator TeamSite
local_atom "P₁" => (signedProgram (cube.cubeID paid)).program
local_atom "blank₁" => TimedProcessor.scaleData (P₁)
  (siteLibrary SparseExterior.driver) (fun _ : Fin 8 => some false) (geo₁)
  (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => false) (fun _ _ _ => false)
local_atom "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local_atom "table₁" => (located₁).raw.reserve ceiling₁
local_atom "hold₁" => cal.frozenRouteBlock chart reader chargeFit

local_atom "params₁" => pairedTableParameters (l+1) (size₁)
local_atom "scalars₁" => Fintype.card (paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
local_atom "public₁" => ⌈publicWork (cube.pred+1) scales.α (r₁) (l+1) (R₁+1)⌉₊
local_atom "local₁" => ⌈localWork (cube.pred+1) (E+2) scales.α (ξ₁) (r₁) (l+1) (R₁+1)⌉₊
local_atom "route₁" => 512*(cube.pred+1+BorderVNP.Cube.Tally.selectorWidth cube.pred cube.copies cube.h+1)
local_atom "fixed₁" => (CubeConstants.install (cube.cubeID paid)).slots
local_atom "argWidth" => BorderVNP.Cube.Tally.argumentWidth cube.pred cube.b cube.h cube.copies cube.width
local_atom "finish₁" => ScheduleClock.cubeCoefficient cube.pred cube.b cube.h cube.copies cube.width argWidth
local_atom "read₁" => BorderVNP.Cube.TeamRowClock.physicalCoefficient cube.pred cube.b cube.h cube.copies cube.width

attribute [local irreducible] ChosenReader.DeployedClockRequest
  BootedPinStart.SupportedBootClock BootedPinStart.AllBootChargedVisits

set_option cleanup.letToHave false in
set_option maxHeartbeats 6500000 in
/-- The true stage charges at every returned original prefix give the five
windows on the supported positive execution at the same pin. -/
theorem SignedCalendarAt.frozenClockOfBareVisits
    (pin : Fin ((pairedTableParameters (l+1) size₁+2)*(budget₁+6)) → Bool)
    (rectangle : 512*((R₁+1)+1)*(params₁+scalars₁+1)*(w₁+1)+(7+reader.charge)≤r₁)
    (charged : cal.FrozenBareVisitCharges grid qpos position chart reader chargeFit pin) :
    cal.FrozenClockAtPin grid qpos position chart reader chargeFit pin
      (ScheduleClock.uniformWindows r₁ (R₁+1) outside₁ public₁ local₁ route₁ fixed₁ finish₁ read₁) := by
  let bounds := cal.frozenBootBounds grid qpos position chart reader chargeFit
  let clock := cal.frozenSewnPacketClock grid qpos position chart reader chargeFit
  exact @ChosenReader.clockOfDeployedChargedVisits F inferInstance D m
      (BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width) inferInstance
      paid (φ ∘ cube.table) q l size₁ ord common chart inferInstance inferInstance
      R₁ r₁ w₁ (budget₁+6) _ a₁ ℓ₁ ec₁ axes d₁ reader prog₁ P₁ blank₁ (geo₁).fits order₁ W₁ position
      (Fintype.card (((W₁).routedFine position).Site)) (Fintype.card (((W₁).routedFine position).Edge))
      (Fintype.card (Fin (r₁) × Fin (publicWidth (tape₁)))) sites₁ edges₁ ports₁
      copies₁ ((fan S)^T₁) header layout₁ cap₁ (located₁).outputs w₁ table₁ task₁ outside₁ hold₁
      bounds.1 bounds.2.1 bounds.2.2.1 bounds.2.2.2.1 bounds.2.2.2.2.1 bounds.2.2.2.2.2.1
      bounds.2.2.2.2.2.2.1 clock public₁ local₁ route₁ fixed₁ finish₁ read₁ pin
    (cal.frozenJointClock grid qpos position chart reader chargeFit rectangle) charged

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarChosenBareClock.lean
section

/-! # The chosen windows on the charged original bare boots -/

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

local_atom "layout₁" => cal.frozenLayout chart reader chargeFit
local_atom "initial₁" => reader.startupArenaWith (n:=l+1) (reg:=64)
  (prog₁) (a₁) (ℓ₁) (layout₁).header
local_atom "plan₁" => cal.seed.choose
local_atom "W₁" => cal.frozenWitness
local_atom "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local_atom "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local_atom "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local_atom "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local_atom "x₁" => fun _ : Unit => false

local_atom "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local_atom "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit

local_atom "hold₁" => cal.frozenRouteBlock chart reader chargeFit
local_atom "boots₁" => cal.frozenSites_boots grid qpos position chart reader chargeFit hold₁
local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local_atom "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local_atom "qdim" => pairedTableParameters (l+1) size₁+Fintype.card identifiers
local notation3 (prettyPrint := false) "fullPin" h => (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode h

open RoutingISA.Evaluator.ScheduleClock TeamContraction.JointHeader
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

attribute [local irreducible] SignedCalendarAt.FrozenBareVisitCharges SignedCalendarAt.FrozenClockAtPin

set_option cleanup.letToHave false in
set_option maxHeartbeats 4000000 in
/-- The lead rectangle on the common length and its calibrated prices give
the chosen clock directly on a charged original boot family. -/
theorem SignedCalendarAt.frozenChosenClockOfBare
    (oper : FrozenExecutionAt cube b φ q adv c charge header (hm:=hm) (l+1))
    (pin : Fin pins₁ → Bool)
    (charged : cal.FrozenBareVisitCharges grid qpos position chart reader chargeFit pin) :
    cal.FrozenClockAtPin grid qpos position chart reader chargeFit pin
      (scales.chosenSignedWindows cube E (l+1) r₁) := by
  have rectangle := (oper.post l rfl chart reader chargeFit).2
  have prices : scales.chosenSignedWindows cube E (l+1) r₁ = selectedCost := (cal.frozenPhaseCharges).1
  exact Eq.mpr (congrArg (cal.FrozenClockAtPin grid qpos position chart reader chargeFit pin) prices)
    (cal.frozenClockOfBareVisits grid qpos position chart reader chargeFit pin rectangle charged)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedReportBounds.lean
section

/-! # Local bounds on the selected signed report rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP
open VPVNP.ParseGrammar EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pins link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local_atom "axes" => Fintype.card (Cube D)
local_atom "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local_atom "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
local_atom "C" => plan.compiled
local_atom "mass" => initialMass (D:=D) (k+1) r d copies header
local_atom "budget" => boundaryBudget S mass
local_atom "word₀" => 60*logWidth r (k+1)
local_atom "seedBlock" => GridHosts.inputBlockWidth r (k+1) axes d
local_atom "seedCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local_atom "desc" => seedDescriptionWidth (k+1) r axes d (header*logWidth r (k+1)) (BottomGridBank.bodyBudget seedCap)

variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local_atom "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local_atom "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local_atom "baseProg" => Boundary.wiredSeedStatePrograms S W position code sites edges ports copies table words
local_atom "source" => EnrichedTape.base (Gadget := Gadget) p fit W position leaf rfl
local_atom "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local_atom "M" => (C).machine
local_atom "rows" => (C).privateSiteRows key seeds
local_atom "oldPorts" => privatePorts S key
local_atom "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
local_atom "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local_atom "net" => EnrichedTape.network (pins := pins) p fit position free count M leaf rfl q
local_atom "host" => ((Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2))).symm.toEmbedding.trans
  (enrichedOuterHosts M leaf q).site)
local_atom "lastProgs" => (C).machine.terminalPrivatePrograms rows (num ∘ pos) leaf baseProg q
local_atom "programs" => enrichedSewnPrograms G₁ axes d order position count M leaf rfl (Flat.portRows T (oldPorts T))
  hp q lastProgs
local_atom "slabs" => fun j : Fin ((fan S)^T) × (Fin axes → Deck (d+2)) => W.seedSlab position code sites edges ports j.2
local_atom "hidden" => W.bottomChoicesEquiv position edges slabs (fun _ => rfl)

open BorderVNP.Cube (TableEntry)
open BorderVNP.Cube.Physical Packing.CellAddresses Packing.BottomReports
open BorderVNP.Packing.RoutingOutputs.NativeDemands
open RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open DiagonalTallyAllocation DiagonalTallyCellReports ReportDirectory

variable {F : Type} [Field F] (cube : FixedCube F) (α ξ : ℝ)
    (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)

variable (parameters : RoutingISA.SignedTaskArena.Parameters)
local_atom "gap" => parameters.privateGap
local_atom "deliveries" => freeDirectory R r ((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))
  link tiles seedBlock ((fan S)^T*tiles) desc
local_atom "cell" => fun v : (net).Site => number (reduceMove (depth S (d+1) T) ((lastState).route.origin v))
local_atom "edge" => FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp (lastState).rows.edge
local_atom "port" => (finProdFinEquiv.toEmbedding : FreeBlock R tiles ↪ Fin ((R+1)*tiles))
local_atom "original" => originalDescriptionRows M leaf q deliveries rfl order
local_atom "live" => (Equiv.refl (FreeBlock R tiles)).toEmbedding
local_atom "packed" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap q
local_atom "allRows" => calibrated G₀ lit order position W code sites edges ports table words good
local_atom "rowBudget" => (allRows).choose_spec q number edge port gap
local_atom "demandRows" => RoutingOutputs.NativeDemands.rows net cell edge port deliveries original live gap
local_atom "recv" => RoutingOutputs.NativeDemands.receiver net cell edge port deliveries original live gap (allRows).choose
local_atom "weight" => fun z : Fin (demandRows).length => (demandRows)[z.val].width

local_atom "B" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap

variable (arenaBase profileBits : ℕ)
local_atom "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local_atom "task" => (SignedTaskArena.Layout.mk arena (cube.cubeID e) parameters)
variable (frame origin : Fin (R+1) → ℕ)
local_atom "charts" => fun u : Fin (R+1) =>
  reportLayout (task).before (task).after (frame u)
    (RoutingOutputs.controlsBase (origin u) (arena).cables cells (deliveries).entries ((R+1)*tiles))
    parameters.parameters parameters.siteWidth parameters.bodyCap (arena).stop
local_atom "home" => fun j : Fin (deliveries).entries => (B).cell (original j)
local_atom "charges" => placedSize net (B).programs
local_atom "supply" =>
  fun c : ℕ => suppliedSize net (fun v => ((B).cell v).val) c
local_atom "wire" => fun c : ℕ =>
  guessedSize net (fun v => ((B).cell v).val) c+siteSize net (fun v => ((B).cell v).val) c charges
local_atom "sourceSlot" => fun j : Fin (deliveries).entries =>
  (arena).cellBank+(home j).val*(arena).cellStride+
    (RoutingOutputs.NativeDemands.destination net cell edge port deliveries original live gap (.inl j)).2
local_atom "boxStart" => fun j : Fin (deliveries).entries =>
  siteBase net (B).cell (home j) (B).siteID charges (Subtype.mk (original j) rfl)
local_atom "bundleIdx" => descriptionOrder (leaf).val.pack ((fan S)^T) tiles (deliveries).entries rfl order
local_atom "ch" => (groupedGridRows G₀ axes d order position copies).edge
local_atom "gp" => (Equiv.refl (Fin tiles)).toEmbedding
local_atom "bundle" => fun j : Fin (deliveries).entries =>
  W.seedUseBundle position code sites edges ports ch gp ((bundleIdx j).2) (sourceSlot j) (boxStart j) copies (fun _ => false)

local_atom "core" => fun j : Fin (deliveries).entries =>
  W.seedCoreBundle position code sites edges ports ((bundleIdx j).2) (sourceSlot j) (boxStart j) copies
local_atom "received" => plan.signedReceivedRows p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin

open CellSparse
open Packing.InheritedBank Packing.BottomReports

/-- Each actually received cell of the selected signed layout satisfies the
compiler resource checks on its genuine ordered seed roster. This applies to
every routed selector and to every owner table agreeing on occupied sites. -/
theorem signedReceivedRows_bounds (hm : 0 < m) (hr : 0 < r) (short : seedBlock ≤ link)
    (gpos : 0 < parameters.report.gadgets) (fits : ∀ z, num (pos z) ≤ parameters.report.gadgets-1)
    (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (owner : Fin (B).siteRows → ℕ)
    (owners : ∀ x, owner ((B).siteID x)=((B).cell x).val) {level ext limit : ℕ} :
    let size := S.publicProgramFactor^T*mass
    let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    let Z := signedMarkedLimit copies seedCap coeff size
    SignedReceivedScale level ext parameters.report.countWidth parameters.report.gadgets size
      (max (tableLimit e) (max 8 seedCap)) Z limit →
    ReceivedBounds (received v) net (B).cell (B).siteID owner (B).programs original core
      (fun c => Packing.BundleDirectory.sourceRows home c.val) level ext Z (parameters.report.gadgets-1)
      (tableLimit e) (16*(e.count+1)) limit := by
  intro size coeff Z scale
  apply signedSewn_receivedBounds W position code sites edges ports table C words good seeds key (num ∘ pos) G₁
    count hp rfl hm desc q number short gpos fits (received v) core
    (fun c => Packing.BundleDirectory.sourceRows home c.val) scale (B).siteID owner original owners
    (fun _ => ⟨rfl,rfl⟩)
  · exact plan.signedReportRetainedBirths p fit W position code sites edges ports table words
      good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits
  · exact fun _ => (List.nodup_finRange _).filter _
  · exact fun _ _ h => Packing.BundleDirectory.mem_sourceRows.mp h
  · intro c j _
    exact plan.signedReportOrigins_positive p fit W position code sites edges ports table words good seeds
      free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits hr j
  · exact plan.signedReceivedRows_useCount p fit W position code sites edges ports table words good seeds
      free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v

include frame origin in
/-- On the actual selected history, every physical final cell's complete supplied
and report columns fit in the checked sparse input extent. The layout is fixed
before any report assignments or aggregate-claim bits. -/
theorem signedReceivedRows_supply (hm : 0 < m) (hr : 0 < r) (short : seedBlock ≤ link)
    (gpos : 0 < parameters.report.gadgets) (fits : ∀ z, num (pos z) ≤ parameters.report.gadgets-1)
    (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) {level ext limit : ℕ} :
    let size := S.publicProgramFactor^T*mass
    let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    let Z := signedMarkedLimit copies seedCap coeff size
    SignedReceivedScale level ext parameters.report.countWidth parameters.report.gadgets size
      (max (tableLimit e) (max 8 seedCap)) Z limit →
    ∀ c : Fin cells, suppliedSize net (B).cell c+
      (parameters.report.gadgets*parameters.report.countWidth+
       weightedCopies ((Packing.BundleDirectory.sourceRows home c.val).map bundle))≤ext := by
  intro size coeff Z scale c
  let owner := fun j : Fin (B).siteRows => if h : ∃ v, (B).siteID v=j then ((B).cell h.choose).val else 0
  have fixed x : owner ((B).siteID x)=((B).cell x).val := by
    dsimp only [owner]
    have named : ∃ v,(B).siteID v=(B).siteID x := ⟨x,rfl⟩
    rw [dite_eq_left named]
    exact congrArg (fun v => ((B).cell v).val) ((B).siteID.injective named.choose_spec)
  have bounds := plan.signedReceivedRows_bounds p fit W position code sites edges ports table words good seeds free count
    pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin hm hr short gpos fits
    v owner fixed scale
  have total := ReceivedBounds.report_supply_room (received v) net (B).cell (B).siteID owner (B).programs original core
    (fun z => Packing.BundleDirectory.sourceRows home z.val) bounds home bundle
    parameters.report.gadgets parameters.report.countWidth (fun _ => ⟨rfl,rfl⟩)
    (plan.signedReceivedRows_bundles p fit W position code sites edges ports table words good seeds free count pos num
      hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v) c
  rw [(FinalReports.bank_sizes net (B).cell (fun z => ((B).programs z).program) c).2.2] at total
  exact total

include frame origin in
/-- At the quarter-power exterior extent, the complete supplied and report words of
each real receiver fit the stride in the selected physical task. -/
theorem signedReceivedRows_supply_stride (hm : 0 < m) (hr : 0 < r) (short : seedBlock ≤ link)
    (gpos : 0 < parameters.report.gadgets) (fits : ∀ z, num (pos z) ≤ parameters.report.gadgets-1)
    (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) {level limit : ℕ} :
    let size := S.publicProgramFactor^T*mass
    let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    let Z := signedMarkedLimit copies seedCap coeff size
    SignedReceivedScale level (TeamScales.width (k+1) (1/4)) parameters.report.countWidth parameters.report.gadgets size
      (max (tableLimit e) (max 8 seedCap)) Z limit →
    ∀ c : Fin cells, suppliedSize net (B).cell c+
      (parameters.report.gadgets*parameters.report.countWidth+
       weightedCopies ((Packing.BundleDirectory.sourceRows home c.val).map bundle))≤(arena).cellStride := by
  intro size coeff Z scale c
  have used := plan.signedReceivedRows_supply p fit W position code sites edges ports table words good seeds free count
    pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin hm hr short gpos fits v
    scale c
  apply used.trans
  change TeamScales.width (k+1) (1/4) ≤ 3*(r*(k+1))^2+1
  have cap : TeamScales.width (k+1) (1/4) ≤ k+1 := Nat.floor_le_of_le (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k) : (1:ℝ)≤((k+1:ℕ):ℝ)) (by norm_num : (1/4:ℝ)≤1))
  have product := Nat.le_mul_of_pos_left (k+1) hr
  have square : r*(k+1) ≤ (r*(k+1))^2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hr (Nat.succ_pos _))
  omega

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalSelectedReportPass.lean
section

/-! # Checked private rows of a surviving selected signed path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP
open VPVNP.ParseGrammar EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pins link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local_atom "axes" => Fintype.card (Cube D)
local_atom "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local_atom "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
local_atom "C" => plan.compiled
local_atom "mass" => initialMass (D:=D) (k+1) r d copies header
local_atom "budget" => boundaryBudget S mass
local_atom "word₀" => 60*logWidth r (k+1)
local_atom "seedBlock" => GridHosts.inputBlockWidth r (k+1) axes d
local_atom "seedCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local_atom "desc" => seedDescriptionWidth (k+1) r axes d (header*logWidth r (k+1)) (BottomGridBank.bodyBudget seedCap)

variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local_atom "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local_atom "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local_atom "baseProg" => Boundary.wiredSeedStatePrograms S W position code sites edges ports copies table words
local_atom "source" => EnrichedTape.base (Gadget := Gadget) p fit W position leaf rfl
local_atom "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local_atom "M" => (C).machine
local_atom "rows" => (C).privateSiteRows key seeds
local_atom "oldPorts" => privatePorts S key
local_atom "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
local_atom "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local_atom "net" => EnrichedTape.network (pins := pins) p fit position free count M leaf rfl q
local_atom "host" => ((Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2))).symm.toEmbedding.trans
  (enrichedOuterHosts M leaf q).site)
local_atom "lastProgs" => (C).machine.terminalPrivatePrograms rows (num ∘ pos) leaf baseProg q
local_atom "programs" => enrichedSewnPrograms G₁ axes d order position count M leaf rfl (Flat.portRows T (oldPorts T))
  hp q lastProgs
local_atom "slabs" => fun j : Fin ((fan S)^T) × (Fin axes → Deck (d+2)) => W.seedSlab position code sites edges ports j.2
local_atom "hidden" => W.bottomChoicesEquiv position edges slabs (fun _ => rfl)

open BorderVNP.Cube (TableEntry)
open BorderVNP.Cube.Physical Packing.CellAddresses Packing.BottomReports
open BorderVNP.Packing.RoutingOutputs.NativeDemands
open RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open DiagonalTallyAllocation DiagonalTallyCellReports ReportDirectory

variable {F : Type} [Field F] (cube : FixedCube F) (α ξ : ℝ)
    (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)

variable (parameters : RoutingISA.SignedTaskArena.Parameters)
local_atom "gap" => parameters.privateGap
local_atom "deliveries" => freeDirectory R r ((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))
  link tiles seedBlock ((fan S)^T*tiles) desc
local_atom "cell" => fun v : (net).Site => number (reduceMove (depth S (d+1) T) ((lastState).route.origin v))
local_atom "edge" => FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp (lastState).rows.edge
local_atom "port" => (finProdFinEquiv.toEmbedding : FreeBlock R tiles ↪ Fin ((R+1)*tiles))
local_atom "original" => originalDescriptionRows M leaf q deliveries rfl order
local_atom "live" => (Equiv.refl (FreeBlock R tiles)).toEmbedding
local_atom "packed" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap q
local_atom "allRows" => calibrated G₀ lit order position W code sites edges ports table words good
local_atom "rowBudget" => (allRows).choose_spec q number edge port gap
local_atom "demandRows" => RoutingOutputs.NativeDemands.rows net cell edge port deliveries original live gap
local_atom "recv" => RoutingOutputs.NativeDemands.receiver net cell edge port deliveries original live gap (allRows).choose
local_atom "weight" => fun z : Fin (demandRows).length => (demandRows)[z.val].width

local_atom "B" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap

variable (arenaBase profileBits : ℕ)
local_atom "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local_atom "task" => (SignedTaskArena.Layout.mk arena (cube.cubeID e) parameters)
variable (frame origin : Fin (R+1) → ℕ)
local_atom "charts" => fun u : Fin (R+1) =>
  reportLayout (task).before (task).after (frame u)
    (RoutingOutputs.controlsBase (origin u) (arena).cables cells (deliveries).entries ((R+1)*tiles))
    parameters.parameters parameters.siteWidth parameters.bodyCap (arena).stop
local_atom "home" => fun j : Fin (deliveries).entries => (B).cell (original j)
local_atom "charges" => placedSize net (B).programs
local_atom "supply" =>
  fun c : ℕ => suppliedSize net (fun v => ((B).cell v).val) c
local_atom "wire" => fun c : ℕ =>
  guessedSize net (fun v => ((B).cell v).val) c+siteSize net (fun v => ((B).cell v).val) c charges
local_atom "sourceSlot" => fun j : Fin (deliveries).entries =>
  (arena).cellBank+(home j).val*(arena).cellStride+
    (RoutingOutputs.NativeDemands.destination net cell edge port deliveries original live gap (.inl j)).2
local_atom "boxStart" => fun j : Fin (deliveries).entries =>
  siteBase net (B).cell (home j) (B).siteID charges (Subtype.mk (original j) rfl)
local_atom "bundleIdx" => descriptionOrder (leaf).val.pack ((fan S)^T) tiles (deliveries).entries rfl order
local_atom "ch" => (groupedGridRows G₀ axes d order position copies).edge
local_atom "gp" => (Equiv.refl (Fin tiles)).toEmbedding
local_atom "bundle" => fun j : Fin (deliveries).entries =>
  W.seedUseBundle position code sites edges ports ch gp ((bundleIdx j).2) (sourceSlot j) (boxStart j) copies (fun _ => false)

local_atom "core" => fun j : Fin (deliveries).entries =>
  W.seedCoreBundle position code sites edges ports ((bundleIdx j).2) (sourceSlot j) (boxStart j) copies
local_atom "received" => plan.signedReceivedRows p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin

open CellSparse
open Packing.InheritedBank Packing.BottomReports

local_atom "programMass" => S.publicProgramFactor^T*mass
local_atom "wordCoeff" => (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
local_atom "marked" => signedMarkedLimit copies seedCap wordCoeff programMass
local_atom "scheduleRows" => 16*(e.count+1)
local_atom "lowScale" => TeamScales.width (k+1) (1/5)
local_atom "highScale" => TeamScales.width (k+1) (1/4)
local_atom "origins" => fun c : Fin (B).cells => Packing.BundleDirectory.sourceRows home c.val
local_atom "bottom" => fun c => ((origins) c).map core

/-- The ordered assigned cells on a jointly decoded routed core, including
the original seed reports at the width and owner of each surviving cell. -/
noncomputable def signedAssignedCells
    (pin : Ports (fun _ : FreeBlock R tiles => seedBlock)) (v : (B).Route cube.width × (B).Bank)
    (owner : Fin (B).siteRows → ℕ) : ∀ u, List (AssignedCell (charts u)) :=
  (received v.1.val).assigned net (B).cell (B).siteID (B).edgeID (B).portID (B).programs
    (B).owners (B).slot pin owner bottom v.1.val v.2

local_atom "proposed" =>
  plan.signedAssignedCells p fit W position code sites edges ports table words good seeds free count pos num hp q
    cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin

/-- On the selected route, all original assigned rows pass the actual native cell
clock. The reduced owner and original bundle order here are the ones installed
before guessing the private bits. -/
theorem signedReceivedRows_guarded (hm : 0 < m) (hr : 0 < r) (short : seedBlock ≤ link)
    (gpos : 0 < parameters.report.gadgets) (fits : ∀ z, num (pos z) ≤ parameters.report.gadgets-1)
    (pin : Ports (fun _ : FreeBlock R tiles => seedBlock))
    (v : (B).Route cube.width × (B).Bank) (owner : Fin (B).siteRows → ℕ)
    (owners : ∀ x, owner ((B).siteID x)=((B).cell x).val)
    {cost breadth exponent steps : ℕ}
    (scale : SignedReceivedScale lowScale highScale parameters.report.countWidth parameters.report.gadgets programMass
      (max (tableLimit e) (max 8 seedCap)) marked (cost*(logWidth r (k+1)+1)^exponent))
    (scheduled : PrivateCellBudgetAt 3076 (tableLimit e) (breadth+10) (steps+1) scheduleRows cost exponent (k+1) r)
    (wbound : parameters.report.countWidth ≤ k+1)
    (idBound : (parameters.report.gadgets-1).size+1≤breadth*(logWidth r (k+1)+1)^steps)
    (guard : (B).Guard pin v) :
    ∀ u c, c ∈ proposed pin v owner u → c.Passing parameters.report.countWidth (k+1) := by
  have bounds := plan.signedReceivedRows_bounds p fit W position code sites edges ports table words good seeds
    free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin
    hm hr short gpos fits v.1.val owner owners scale
  have guard' := ((B).guard_iff_received pin owner owners v ((received v.1.val).countReports net (B).cell (B).programs)).mp guard
  exact scheduled_guarded_reports scheduled (Nat.succ_pos k) hr (by omega) (le_refl _) (le_refl _)
    scale.publicWord wbound idBound scale.marked (received v.1.val) net (B).cell (B).siteID (B).edgeID
    (B).portID (B).programs (B).owners (B).slot pin owner original core origins bounds v.1.val v.2 guard'

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalLocalReportAllocation.lean
section

/-! # Allocating a returning team's own original report directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes BottomReports Cover TeamContraction GridPlacement
open Diagonal.CellEntries Diagonal.ExternalSew DiagonalTallyCellReports DiagonalTallyAllocation RoutingISA
open SignedTaskArena FiniteEvaluator ReportDirectory Packing.BundleDirectory
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical BigOperators

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {N leaves copies : ℕ} (origin : Fin N ≃ Fin leaves × (Fin q → Deck (depth+2)))
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin s) (edges : (W.routedFine position).Edge ↪ Fin m)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa)
    (slot base : Fin N → ℕ) (bank : Fin N → ℕ → Bool)
    (task : SignedTaskArena.Layout) (home : Fin N → Fin task.cube.cells)
    (teamNumbers : Fin leaves × Fin copies ↪ Fin task.cube.teams)
    (params : GrammarLabel (Fin n × Bool) (Fin g) n ↪ Fin task.p.parameters)
    {frame ctl team offsets live nports b w : ℕ}

local_atom "src" => W.retainedBundle (copies:=copies) position origin code sites edges ports channels groups slot base bank
local_atom "prog" => task.openInputs team frame offsets ctl live nports N b home (ReportBundle.header ∘ src)
local_atom "dir" => task.bundleLayout frame ctl N
local_atom "ctrl" => task.controlRows team frame offsets ctl live nports
local_atom "rep" => reportLayout task.before task.after frame ctl task.p.parameters task.p.siteWidth task.p.bodyCap task.cube.stop
local_atom "reserve" => reportBounds task.cube (leaves*GridHosts.tileCount q depth)
  (seedSiteCapacity n r q depth) task.p.parameters (Nat.clog 2 (r*(2*d.val+1)+1)) task.p.report.gadgets w

include teamNumbers params in
/-- The scanner's original cell list is allocated on the memory of this team's
own opening. Each stable source row comes from its real wired seed. -/
theorem localDirectory_allocation (axis : Fin (task.cube.n+1)) (owned : ℕ → ℕ)
    (digits : ℕ → Fin task.p.report.gadgets → Fin task.p.report.countWidth → Bool)
    (room : task.OpenRoom frame offsets ctl live nports N (2^b) w)
    (place : OpenSuffix.Placement prog task.cube task.before frame owned)
    (layout : task.p.report=reserve)
    {wp wd X P L reader : ℕ}
    (windows : task.FinishWindows r w wp wd (Nat.clog 2 (r*(2*d.val+1)+1)) X P L reader)
    (rpos : 1≤r) (stride : 3*(r*n)^2+1 ≤ task.cube.cellStride)
    (supplied : ∀ c : Fin task.cube.cells, owned (offsets+2*task.cube.cables+c.val) ≤ TeamScales.width n (1/5)) :
    let initial := grouped dir home src (OpenSuffix.hostImage frame owned)
    let original := directoryCells dir ctrl rep home src initial digits
    ReportAllocation task.before task.after (task.cube.cellWriter frame ctl axis) rep original task.after.reportCursor := by
  have ranges := physicalReportRows_room (copies:=copies) (fun _ : Fin leaves => W) position origin code
    (fun _ => sites) (fun _ => edges) ports channels groups slot base bank task.cube teamNumbers params
    task.p.report.gadgets w home
  have expanded : (∑ j,(src j).useCount) ≤ task.p.report.uses := by
    rw [layout]
    exact ranges.2.2.1
  have word : task.p.report.countWidth=w := congrArg Bounds.countWidth layout
  have uses : task.p.report.uses=task.cube.teams*(task.p.parameters*Nat.clog 2 (r*(2*d.val+1)+1)) :=
    congrArg Bounds.uses layout
  have receive c := windows.reportSupplyStride rpos (Nat.zero_lt_of_lt d.isLt) word uses stride
    src home expanded owned offsets c (supplied c)
  apply task.signedDirectoryAllocation home src place room axis digits receive
  · rw [layout]
    exact ranges.2.2.2
  · rw [layout]
    exact ranges.2.1
  · rw [layout]
    exact ranges.2.2.1

end Packing.DeckGrid.WiredWitness

namespace RoutingISA.SignedTaskArena

open FiniteEvaluator DiagonalTallyCellReports ReportDirectory Evaluator Packing RoutingOutputs DiagonalTallyAllocation

variable (task : Layout) {frame origin ports bundles R b w : ℕ} (u : Fin (R+1))
    (axis : Fin (task.cube.n+1)) (home : Fin bundles → Fin task.cube.cells)
    (payload : Fin bundles → ReportBundle)
local_atom "table" => bases origin task.cube.cables task.cube.cells bundles
local_atom "ctl" => controlsBase origin task.cube.cables task.cube.cells bundles ports
local_atom "rows" => task.controlRows u.val frame (Bases.ends table) ctl (Bases.livePairs table) ports
local_atom "file" => task.bundleLayout frame ctl bundles
local_atom "rep" => reportLayout task.before task.after frame ctl task.p.parameters task.p.siteWidth task.p.bodyCap task.cube.stop
local_atom "prog" => task.openInputs u.val frame (Bases.ends table) ctl (Bases.livePairs table) ports
  bundles b home (ReportBundle.header ∘ payload)

/-- The raw directory allocated on the owned return is precisely the
source-cell list submitted to the sparse report scanner on this prefix.
Each cell reads its bank, supplied width and private width from its
actual retained publication. -/
theorem Layout.localDirectory_sourceCells (prof initial written owned : ℕ → ℕ)
    (entry : NativeEntry task.cube frame ctl axis R prof initial written)
    (keep : CubeAllocation.HostRetention task.cube frame initial written owned)
    (place : OpenSuffix.Placement prog task.cube task.before frame owned)
    (room : task.OpenRoom frame (Bases.ends table) ctl (Bases.livePairs table) ports bundles (2^b) w)
    (after : ℕ → ℕ)
    (assignment : ∀ c : Fin task.cube.cells, (rows).owner after c.val=(task.cube.receivingOwner frame axis R prof c.val).val)
    (digits : ℕ → Fin task.p.report.gadgets → Fin task.p.report.countWidth → Bool) :
    let middle := grouped file home payload (OpenSuffix.hostImage frame owned)
    directoryCells file rows rep home payload middle digits =
      sourceCells rep home payload u.val ((rows).owner after)
        (fun c => task.cube.cellBank+c*task.cube.cellStride)
        (fun c => initial ((table).ends+2*task.cube.cables+c))
        (fun c => initial ((table).livePairs+2*ports+c)) digits := by
  intro middle
  apply directoryCells_sourceCells rep file rows home payload middle rfl
  intro c hc
  have words := task.signedReportColumns u axis home payload prof initial written owned entry keep place room ⟨c,hc⟩
  exact ⟨words.1.trans (assignment ⟨c,hc⟩).symm,words.2⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalFrozenReportDirectoryAllocation.lean
section

/-! # The chosen frozen report allocation for one local opening -/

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

open FiniteEvaluator ReportDirectory
variable {frame ctl team offsets live nports bitWidth : ℕ}
local_atom "w" => b.physical.word (k+1)
local_atom "digits" => Nat.clog 2 (r*(2*k+1)+1)
local_atom "axes" => Fintype.card (Epoch.Cube D)

/-- The frozen task has exactly the original tile roster, magnitude-bit
width and hidden leaf/copy cardinality used in the local allocation. -/
theorem JointSchedule.frozenReportAllocation_shape
    (length : r=stretch b.ρ (k+1)) (chart : CoverScale.initialDepth (Epoch.Cube D) r (k+1)=depth+1)
    (history : leaves=(epochCopies S)^epochs sc.τ (k+1)) (copyCount : copies=TeamScales.width (k+1) sc.α) :
    (task).p.report = reportBounds (task).cube (leaves*GridHosts.tileCount axes depth)
        (seedSiteCapacity (k+1) r axes depth) (task).p.parameters digits (task).p.report.gadgets w ∧
      leaves*copies=(task).cube.teams := by
  have shape := (b.frozenSignedTask_reports cube (k+1) k size headerFactor initial dir profile ceiling outputs field dirs).2.2.2.1
  rw [←length,chart,Nat.add_sub_cancel,←history,←seedPortCount (D:=D) depth] at shape
  refine ⟨shape,?_⟩
  have actual := (b.sizes (Nat.succ_pos k)).1
  change b.physical.teamsPred (k+1)+1=TeamScales.width (k+1) sc.α*(epochCopies S)^epochs sc.τ (k+1) at actual
  rw [history,copyCount,mul_comm]
  exact actual.symm

/-- Allocate the actual compact report rows from one returned native
opening. The team embedding and grammar numbering are those of the frozen
seed plan; the private bank contents can be arbitrary. -/
theorem JointSchedule.frozenReportDirectory_allocation
    (length : r=stretch b.ρ (k+1)) (chart : CoverScale.initialDepth (Epoch.Cube D) r (k+1)=depth+1)
    (history : leaves=(epochCopies S)^epochs sc.τ (k+1)) (copyCount : copies=TeamScales.width (k+1) sc.α)
    (home : Fin J → Fin (task).cube.cells) (axis : Fin ((task).cube.n+1)) (owned : ℕ → ℕ)
    (counts : ℕ → Fin (task).p.report.gadgets → Fin (task).p.report.countWidth → Bool)
    (room : (task).OpenRoom frame offsets ctl live nports J (2^bitWidth) w)
    (place : OpenSuffix.Placement ((task).openInputs team frame offsets ctl live nports J bitWidth home
      (ReportBundle.header ∘ source)) (task).cube (task).before frame owned)
    {wp wd X P L reader : ℕ} (windows : (task).FinishWindows r w wp wd digits X P L reader)
    (supplied : ∀ c : Fin (task).cube.cells, owned (offsets+2*(task).cube.cables+c.val) ≤ TeamScales.width (k+1) (1/5)) :
    let directory := (task).bundleLayout frame ctl J
    let rows := (task).controlRows team frame offsets ctl live nports
    let rep := reportLayout (task).before (task).after frame ctl (task).p.parameters (task).p.siteWidth (task).p.bodyCap (task).cube.stop
    let opened := grouped directory home source (OpenSuffix.hostImage frame owned)
    let original := directoryCells directory rows rep home source opened counts
    ReportAllocation (task).before (task).after ((task).cube.cellWriter frame ctl axis) rep original (task).after.reportCursor := by
  have shapes := b.frozenReportAllocation_shape (size:=size) cube initial dir headerFactor profile ceiling outputs field dirs
    length chart history copyCount
  let teamNumbers := (finProdFinEquiv.trans (finCongr shapes.2)).toEmbedding
  let params := (ParseTable.numberedLabelEquiv (ParseTable.pairedNumbering (k+1)) k size).toEmbedding
  have hr : 1≤r := by rw [length]; exact stretch_one b.ρ (k+1)
  have stride : 3*(r*(k+1))^2+1 ≤ (task).cube.cellStride := by rw [length]; rfl
  exact W.localDirectory_allocation position origin code sites edges ports channels groups slot base bank
    task home teamNumbers params axis owned counts room place shapes.1 windows hr stride supplied

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalRoutedReportCutSupport.lean
section

/-! # Restoring the whole indexed prefix on joint pre-call support -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open TeamContraction TeamContraction.ProcessorSlots CellMacro.Generator BorderVNP.Cube

variable {X : Type} {R n w axes box lanes selectors symbols : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    {positive support : X → Prop} (U : {x // positive x} → Fin (R+1) → PinStart gen n w)
    (prepared : ∀ x : {x // positive x}, support x.val ↔ jointSupport id (U x))
    (T : {x // positive x ∧ support x} → Fin (R+1) → PositiveTeam id gen n w)
    (same : ∀ x u, (T x u).start=U ⟨x.val,x.property.1⟩ u)


private theorem castPrefix_pair {A B : PinStart gen n w} (h : A=B) (p : A.Prefix id) :
    (⟨B, Equiv.cast (congrArg (fun M : PinStart gen n w => M.Prefix id) h) p⟩ :
      Σ M : PinStart gen n w, M.Prefix id) = ⟨A,p⟩ := by
  subst B
  rfl

/-- The inverse restriction to supported teams recovers the entire indexed
starting machine and prefix, including the native pin return and every visit. -/
theorem positivePrefixes_symm_pair (a : (x : {x // positive x}) × ((u : Fin (R+1)) → (U x u).Prefix id))
    (u : Fin (R+1)) :
    let z := (positivePrefixes U prepared T same).symm a
    (⟨(T z.1 u).start,z.2 u⟩ : Σ M : PinStart gen n w, M.Prefix id) = ⟨U a.1 u,a.2 u⟩ := by
  let x : {x // positive x ∧ support x} := ⟨a.1.val,a.1.property,(prepared a.1).2 (fun v => ⟨a.2 v⟩)⟩
  exact castPrefix_pair (same x u).symm (a.2 u)

end RoutingISA.Evaluator.PinStart

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (live : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
    (hw : 0<w) (size : ∀ i, (args i).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ i, (G.transferFrame i (args i).header (args i).dst).Fits w (base i))
    (width : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)

local_atom "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local_atom "Cube" => Physical.Broadcast axes groups cap
local_atom "Claim" => (Fin ((R+1)*dim*tally) → Bool)
local_atom "headers" => positiveExteriorFieldsEquiv G args live L fixed hw size base fit width
variable {box lanes selectors symbols : ℕ} {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    (U : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w)
    (ib hb sb : Fin (R+1) → ℕ)
    (pinWidth : ∀ x u, (U x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)

variable {Hist : Type} {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
    (code : Hist ↪ (Fin reserve → Bool))
    (valid : ∀ (i : Fin d → Bool) (p : PositiveFields reserve axes groups cap (R+1) dim tally),
      ParsedPreCall G args live L fixed hw size base fit width U ib hb sb pinWidth id i p → ∃ q, code q=p.profile)
    (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
      (Σ c : Physical.Broadcast axes groups cap,
        ParsedPreCall G args live L fixed hw size base fit width U ib hb sb pinWidth id i ⟨code q,c,claim⟩) ≃
      Σ v : Route q,Report i q v)

local_atom "prep" => jointPreparedFields (id := id) (gen := gen) G args live L fixed hw size base fit width U ib hb sb
  pinWidth code valid routed

variable {support : (Exterior R r link → Bool) → Prop}
    (prepared : ∀ x : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext},
      support x.val ↔ PinStart.jointSupport id (U x))
    (T : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext ∧ support ext} →
      Fin (R+1) → PositiveTeam id gen n w)
    (same : ∀ x u, (T x u).start=U ⟨x.val,x.property.1⟩ u)

local_atom "decoded" => supportedPreparedFields G args live L fixed hw size base fit width
  U ib hb sb pinWidth code valid routed prepared T same


set_option maxHeartbeats 325000 in
/-- Joining the profile, relay, and proposed header reconstructs the actual
supported team and its entire prefix from the routed decoder, as one
dependent pair. Consequently every intermediate return may be read on it. -/
theorem supportedPreparedFields_symm_pair (i : Fin d → Bool) (q : Hist) (v : Route q)
    (c : Claim) (a : Report i q v) (u : Fin (R+1)) :
    let z := (decoded).symm ⟨i,q,v,c,a⟩
    let seen := (routed i q c).symm ⟨v,a⟩
    let ext := (headers).symm ⟨(⟨code q,seen.1,c⟩ : Fields),seen.2.1⟩
    let original : (U ext u).Prefix id := ⟨_,seen.2.2 u⟩
    (⟨(T z.1 u).start,z.2 u⟩ : Σ M : PinStart gen n w, M.Prefix id) = ⟨U ext u,original⟩ :=
  PinStart.positivePrefixes_symm_pair U prepared T same ((prep).symm ⟨i,q,v,c,a⟩) u

open RoutingISA.Evaluator.SignedPrep DiagonalTallyCellReports

set_option maxHeartbeats 400000 in
/-- Restore the fitted reports and the observed argument launcher on the
actual supported positive team's prefix. The layout, source tape and scalar
description are all retained. -/
theorem supportedPreparedFields_reportCut (i : Fin d → Bool) (q : Hist) (v : Route q)
    (c : Claim) (a : Report i q v) (u : Fin (R+1)) {l : ReportLayout} {cs : List (ReportCell l)}
    (rows : ReportAssignments cs) (cur : ReportCursor) (desc : ℕ) :
    let z := (decoded).symm ⟨i,q,v,c,a⟩
    let seen := (routed i q c).symm ⟨v,a⟩
    let ext := (headers).symm ⟨(⟨code q,seen.1,c⟩ : Fields),seen.2.1⟩
    let original : (U ext u).Prefix id := ⟨_,seen.2.2 u⟩
    Nonempty (ReportArgumentCut ((U ext u).visited original).reports rows cur desc) →
      Nonempty (ReportArgumentCut ((T z.1 u).start.visited (z.2 u)).reports rows cur desc) := by
  let observation (s : Σ M : PinStart gen n w, M.Prefix id) :=
    Nonempty (ReportArgumentCut (s.1.visited s.2).reports rows cur desc)
  exact (congrArg observation (supportedPreparedFields_symm_pair G args live L fixed hw size base fit width U ib hb sb
    pinWidth code valid routed prepared T same i q v c a u)).mpr


end TeamContraction

end BorderVNP
end Computability
end OAI

end
