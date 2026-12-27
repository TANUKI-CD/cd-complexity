-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.DiagonalReturnedSourceHostOnPrefix
import OAI.Computability.BorderVNP.DiagonalReturnedWriterEligibilityTerm
import OAI.Computability.BorderVNP.DiagonalCalendarNativePublicationPlacement
import OAI.Computability.BorderVNP.DiagonalCalendarCheckedOperation
import OAI.Computability.BorderVNP.DiagonalJointCalibratedClocks
import OAI.Computability.BorderVNP.DiagonalCheckedReturnedSitesTerm
import OAI.Computability.BorderVNP.DiagonalCalendarBuilderAtReplay
import OAI.Computability.BorderVNP.DiagonalCalendarNativeRegisteredGeometry

set_option cleanup.letToHave false

-- OAI/Computability/BorderVNP/DiagonalCalendarCheckedBroadcast.lean
section

/-! # The installed calendar's physical broadcast tests -/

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
local_atom "geoSeed" => ((plan₁).execute tape₁ order₁ position Unit).choose
local_atom "widths₁" => fun i =>
  Fintype.card (Machine.Guess S (d₁+1) (fun _ _ => 60*logWidth r₁ (l+1)) i)
local_atom "slots₁" => fun i =>
  Fintype.equivFin (Machine.Guess S (d₁+1) (fun _ _ => 60*logWidth r₁ (l+1)) i)
local_atom "fit₁" => (plan₁).profile_order_fits widths₁ slots₁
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
local_atom "qdim" => pairedTableParameters (l+1) size₁+Fintype.card identifiers
local notation3 (prettyPrint := false) "fullPin" h => (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode h

/-- The admission proposition in the domain of the selected route decoder. -/
abbrev CheckedRouteInputs.BroadcastChecks {A : Type} {P : Prop} {Q : Sort*} (_route : A → P → Q) := P

open JointHeader Routing

set_option maxRecDepth 11200 in
set_option cleanup.letToHave false in
set_option maxHeartbeats 12000000 in
/-- A returning parsed prefix on the installed calendar has passed the native
range and capacity checks on its own raw declaration. The raw publication
runs from its sampled lead pin before these checks. -/
theorem SignedCalendarAt.frozenCheckedBroadcast
    (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1))
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool) :
    CheckedRouteInputs.BroadcastChecks (cal.frozenRoutedAt grid qpos position chart reader chargeFit values h i hist claim
      ((selectedTask).lookupFrame 0) (cal.frozenFrameEntries grid qpos position chart reader chargeFit values hist)) := by
  intro raw parsed
  let p : PositiveFields cap₁ (selectedTask).cube.n (selectedTask).cube.header.d
      (selectedTask).cube.header.cap (R₁+1) (selectedTask).dim (b.physical.tally (l+1)) :=
    ⟨(codec(values)) hist,raw,claim⟩
  let wired := CellEntries.SewnTape.wiring prog₁ (geo₁).fits free₁ pins₁
  let nodes := (boots₁).2.choose (fullPin h)
  have wordPos : 0<w₁ := grid.word_eq.symm ▸ Nat.pow_pos grid.log_pos
  refine checkedParsedLead (w:=w₁) wired (selectedTask).cube (cube.cubeID paid) addresses (fullPin h) layout₁ hold₁
    wordPos (fun _ => rfl) (fun u => ((selectedSites).publicWords u 0).val)
    (fun u => ((boots₁).1 u).1.physical) (cal.frozenLayout_fields chart reader chargeFit).1 nodes i p _ ?_ parsed
  intro e ex code pinMatches
  let g := (wired.jointGuess (fun u => (addresses u).ibase) (fun u => (addresses u).hbase)
    (fun u => (addresses u).starbase)).symm i 0
  let ret := cal.frozenSites_published_pin grid qpos position chart reader chargeFit routing values hist p rfl hold₁ (fullPin h) e
  let node := nodes ⟨e.val,ret.choose⟩ 0
  let pin := ret.choose_spec 0 g
  have nativeChecked := (cal.frozenPinReturnChecks grid qpos position chart reader chargeFit routing values hist p
    (fullPin h) e 0 node g pin code pinMatches).2
  have eligible := cal.frozenWriter_broadcastAllowed grid qpos position chart reader chargeFit values hist
    (cal.frozenWriterDestinations grid qpos position chart reader chargeFit routing) raw
  close_registered_eligibility nativeChecked eligible

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarRouteInputsOnOriginalReports.lean
section

/-! # Native route inputs from the original report family

Each admitted header returns a physical frame and its builder. The same
selected frames supply both the decoder's site data and its route checks. -/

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

variable (oper : FrozenExecutionAt cube b φ q adv c charge header (hm:=hm) (l+1))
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


local_atom "plan₁" => cal.seed.choose
local_atom "W₁" => cal.frozenWitness
local_atom "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local_atom "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local_atom "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local_atom "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local_atom "x₁" => fun _ : Unit => false

local_atom "selectedTask" => cal.frozenTask oper.grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local_atom "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local_atom "qdim" => pairedTableParameters (l+1) size₁+Fintype.card identifiers
local notation3 (prettyPrint := false) "fullPin" h => (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode h

local notation3 (prettyPrint := false) "frameEntries(" vs ")" =>
  cal.frozenFrameEntries oper.grid qpos position chart reader chargeFit vs



set_option cleanup.letToHave false in
set_option maxHeartbeats 25600000 in
/-- Read the frame, builder and returned reports belonging to an admitted
raw declaration at this pin and its proposed team subtotals. -/
noncomputable def SignedCalendarAt.routeReadbackOnOriginalReports
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (reports : ∀ i hist claim raw allowed,
      cal.LookupReportsAt oper qpos position chart reader chargeFit values h i hist claim raw allowed)
    (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*qdim*w₁) → Bool) :=
  checkedReturnedSites%
    (cal.frozenRoutedAt oper.grid qpos position chart reader chargeFit values h i hist claim
      ((selectedTask).lookupFrame 0) (frameEntries(values) hist)),
    (fun raw allowed => (cal.frozenBuilderAtFromReports oper qpos position chart reader chargeFit
      values h i hist claim raw allowed (reports i hist claim raw allowed)).down),
    (cal.frozenCheckedBroadcast oper.grid qpos position chart reader chargeFit oper.routing values h i hist claim)

attribute [local irreducible] Fintype.card Finset.univ SignedCalendarAt.frozenRoutedAt
  SignedCalendarAt.frozenFrameEntries

set_option cleanup.letToHave false in
set_option maxHeartbeats 25600000 in
/-- The reached native decoder receives these sites, with the checks from
the same original report family at the same raw pin. -/
noncomputable def SignedCalendarAt.routeInputsOnOriginalReports
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (reports : ∀ i hist claim raw allowed,
      cal.LookupReportsAt oper qpos position chart reader chargeFit values h i hist claim raw allowed)
    (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*qdim*w₁) → Bool) :
    cal.FrozenRouteChecks oper.grid qpos position chart reader chargeFit values h
      (fun hi => frameEntries(values) hi) i hist claim := by
  unfold SignedCalendarAt.FrozenRouteChecks
  exact (cal.routeReadbackOnOriginalReports oper qpos position chart reader chargeFit values h
    reports i hist claim).inputs

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarClockFromOriginalRequests.lean
section

/-! # The chosen signed clock from native writer requests on the original report family -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta

set_option maxRecDepth 26000
set_option maxHeartbeats 25600000
set_option cleanup.letToHave false

/-- Instantiate the leading binders in the stored native family in a single substitution.
This preserves its actual request domain, including the physical route and clock. -/
private def onOriginalOperands (family : Expr) (operands : Array Expr) : MetaM Expr := do
  let mut tail := family
  for _ in operands do
    let .forallE _ _ body _ := tail.consumeMData | return ← instantiateForall family operands
    tail := body
  return tail.instantiateRev operands

/-- Retain the name of the original report family in the public replay operation. -/
private def nameOriginalReplay : Expr → Expr
  | .forallE n t body bi =>
    .forallE (if n.eraseMacroScopes == `reports then `replay else n) t (nameOriginalReplay body) bi
  | e => e

/-- Read the same grid, source tables, pin and entries as the actual report checker.
The final proposition and its proof use the same bound request. -/
private def clockOnOriginalRequests : MetaM (List Name × Expr × Expr) := do
  let route ← getConstInfo ``SignedCalendarAt.routeInputsOnOriginalReports
  let issuance ← mkConstWithLevelParams ``SignedCalendarAt.allIssuedPostsOfRequests
  let clock ← mkConstWithLevelParams ``SignedCalendarAt.frozenChosenClockOfWriterPost
  let native ← getConstInfo ``SignedCalendarAt.allIssuedPostsOfRequests
  let .defnInfo chosen ← getConstInfo ``SignedCalendarAt.WriterPostChosenClockRequest
    | throwError "expected the chosen clock request at the frozen pin"
  let routeType := nameOriginalReplay route.type
  forallBoundedTelescope routeType (some routeType.getForallArity) fun allInputs result => do
    unless result.isAppOf ``SignedCalendarAt.FrozenRouteChecks do
      throwError "expected the selected calendar's actual route checks"
    let actual := result.getAppArgs
    unless allInputs.size ≥ 3 && actual.size ≥ 6 do throwError "missing the original pin, history or proposal"
    let setup := actual.extract 0 (actual.size - 6)
    let values := actual[actual.size - 6]!
    let h := actual[actual.size - 5]!
    let originalEntries := actual[actual.size - 4]!
    let entries := originalEntries.etaExpandedStrict?.getD originalEntries
    let inputs := allInputs.extract 0 (allInputs.size - 3)
    let some oper ← inputs.findM? (fun x => do
      return (← x.fvarId!.getUserName).eraseMacroScopes == `oper)
      | throwError "missing the frozen execution"
    let checked := mkAppN (← mkConstWithLevelParams route.name) inputs
    let rate ← mkAppM ``FrozenExecutionAt.post #[oper]
    let nativeArgs := setup ++ #[values, h, entries, rate, checked]
    let implication ← onOriginalOperands native.type nativeArgs
    let .forallE _ request _ _ := implication.consumeMData
      | throwError "missing the charge on the native requests"
    let originalClock := (mkAppN chosen.value setup).headBeta
    unless originalClock.isAppOf ``PostInputTarget do throwError "expected the calibrated clock map"
    let target := (mkApp originalClock.getAppArgs.back! h).headBeta
    unless target.isAppOf ``SignedCalendarAt.FrozenClockAtPin do throwError "expected the original clock at the encoded pin"
    withLocalDeclD `requests request fun requests => do
      let post := mkApp (mkAppN issuance nativeArgs) requests
      let atPin := mkAppN clock (setup ++ #[oper, values, h, entries, checked, post])
      let params := inputs.push requests
      return (route.levelParams, ← mkForallFVars params target, ← mkLambdaFVars params atPin)

open Elab.Command in
set_option Elab.async false in
run_cmd liftTermElabM do
  let (levels, statement, proof) ← clockOnOriginalRequests
  let name := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.clockFromOriginalRequests
  addDecl (.thmDecl { name, levelParams := levels, type := statement, value := proof })
  addDocStringCore name "Every native writer request on the original replay supplies the chosen signed clock at its encoded pin."

end Diagonal

end BorderVNP
end Computability
end OAI

end
