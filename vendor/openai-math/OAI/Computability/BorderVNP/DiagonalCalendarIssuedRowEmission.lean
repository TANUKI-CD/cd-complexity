-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
import OAI.Porting.LocalNotation
import OAI.Porting.Calendar
import OAI.Computability.BorderVNP.DiagonalCalendarLookupBeforeEmission
import OAI.Computability.BorderVNP.DiagonalFundedCableRows
import OAI.Computability.BorderVNP.DiagonalRecordedApplicationTerm
import OAI.Computability.BorderVNP.DiagonalSelectedCalendarPaidEmissionTerm
import OAI.Computability.BorderVNP.DiagonalIssuedEnumerations
import OAI.Computability.BorderVNP.DiagonalCalendarLookupFragmentRoom
import OAI.Computability.BorderVNP.DiagonalCalendarLookupEmissionOwners
import OAI.Computability.BorderVNP.DiagonalCalendarLookupPacketReports
import OAI.Computability.BorderVNP.DiagonalSlottedReturnedReport
import OAI.Computability.BorderVNP.DiagonalSignedSharedCandidate
import OAI.Computability.BorderVNP.DiagonalRegisteredPacketReports
import OAI.Computability.BorderVNP.DiagonalSignedEmittedPrivateBudget
import OAI.Computability.BorderVNP.DiagonalReachedReportOpeningTerm
import OAI.Computability.BorderVNP.DiagonalOriginalReportFrameTerm
import OAI.Computability.BorderVNP.DiagonalSelectedLookupFrameFields
import OAI.Computability.BorderVNP.DiagonalSelectedCalendarObservation
import OAI.Computability.BorderVNP.DiagonalCanonicalCandidateReplay
import OAI.Computability.BorderVNP.DiagonalReportedEndAddressTerm
import OAI.Computability.BorderVNP.DiagonalReturnedHostDelivery

/-! # The sparse call emitted on an original source's report

The original handoff fixes an admitted routed row, the reported cell list and its
retained public words. For each actual sparse emission, the measured original
source words and its slotted writer suffice to pay its private evaluator.
-/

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

variable (oper : FrozenExecutionAt cube b φ q adv c charge header (hm:=hm) (l+1)) (qpos : 1 ≤ Q)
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
local_atom "located₁" => cal.locatedGateTable oper.grid qpos position (initial₁)
local_atom "plan₁" => cal.seed.choose
local_atom "W₁" => cal.frozenWitness
local_atom "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local_atom "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local_atom "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local_atom "number₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local_atom "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local_atom "x₁" => fun _ : Unit => false

local_atom "selectedTask" => cal.frozenTask oper.grid qpos position chart reader chargeFit
local_atom "selectedSites" => cal.frozenSites oper.grid qpos position chart reader chargeFit
local_atom "table₁" => (located₁).raw.reserve ceiling₁
local_atom "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local_atom "fresh₁" => (initial₁).next+7*(directory₁).candidates
local_atom "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local_atom "P₁" => (signedProgram (cube.cubeID paid)).program
local_atom "free₁" => (selectedSites).enrichedFree prog₁ P₁ (l+1) ec₁ ℓ₁
local_atom "geoSeed" => ((plan₁).execute tape₁ order₁ position Unit).choose
local_atom "arenaBase" =>
  Allocation.stop ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁ w₁
open BorderVNP.Cube.Physical BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit

local_atom "hold₁" => cal.frozenRouteBlock chart reader chargeFit
local_atom "bounds₁" => cal.frozenSpliceBounds oper.grid
local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local_atom "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local_atom "qdim" => pairedTableParameters (l+1) size₁+Fintype.card identifiers

open JointHeader Routing RoutingISA.Evaluator.SignedPrep CellEntries
local_atom "planner₁" => cal.frozenPlannerTask oper.grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "elig(" vs "," hist ")" =>
  (plan₁).signedBroadcastAllowed prog₁ (geo₁).fits W₁ position tag₁ sites₁ edges₁ ports₁ vs
    ((geoSeed).eval x₁) (leaf(vs)).property free₁ oper.grid.count (bounds₁).2.1 hist cube scales.α ξ₁
    (bounds₁).1 (geo₁).literalSize (bounds₁).2.2 number₁ (selectedTask).p arenaBase cap₁


open Packing.RoutingOutputs RoutingISA.SignedTaskArena GeometryFrameEncoding
open VPVNP.VerifierNetwork BorderVNP.PackedHistoryCircuit

set_option cleanup.letToHave false
set_option maxRecDepth 22000
set_option maxHeartbeats 20000000

local_atom "wiring₁" => SewnTape.wiring (regs:=64) (w:=w₁) (ec:=ec₁) (width:=w₁+1)
  prog₁ (geo₁).fits ((selectedSites).enrichedFree prog₁ (signedProgram (cube.cubeID paid)).program (l+1) ec₁ ℓ₁) pins₁


open CellPacketGeometry.History.Native FiniteEvaluator SignedPrep FragmentRows CellDispatch


open Lean Meta Elab Term in
local elab "atReportedPrefix% " family:ident " [" parameters:ident,* "]" : term => do
  let readLocal (id : TSyntax `ident) : TermElabM Expr := do
    let val ← getFVarFromUserName id.getId
    addTermInfo' id val
    return val
  let report ← readLocal family
  let values ← parameters.getElems.mapM readLocal
  return mkAppN report values

open Lean Meta Elab Term CellPacketGeometry.History.Native in
private def restoredReportApplication (rows sent : Expr) : MetaM Expr := do
  RecordedApplication.fromEvidence ``ReportArgumentEmission.onReportRows `sent
    #[(`rows, rows), (`sent, sent)] fun values => do
    let rows := values[0]!
    let sent := values[1]!
    let some actual ← whnfUntil (← inferType sent) ``ReportArgumentEmission
      | throwError "expected the full argument of the returned sparse emission"
    let some names ← whnfUntil (← inferType rows) ``Eq
      | throwError "expected the original ordered reports"
    return (actual.getAppArgs ++ #[names.getAppArgs[2]!, rows, sent], actual.getAppFn.constLevels!)

open Lean Meta Elab Term CellPacketGeometry.History.Native in
/-- Keep the fourteen original emission binders together when restoring the
ordered sparse rows. The fifteenth operand is the measured stopping bound. -/
local elab "restoredSparseEmission%" rows:term:max priced:term:max stop:term:max : term => do
  let restored ← elabTerm rows none
  let applied ← elabTerm priced none
  let limit ← elabTerm stop none
  forallBoundedTelescope (← inferType applied) (some 14) (whnfType := true) fun xs _ => do
    unless xs.size == 14 do throwError "expected the complete physical emission"
    let emitted := mkAppN applied (xs.push limit)
    let result ← restoredReportApplication restored emitted
    mkLambdaFVars xs (ShareCommon.shareCommon' result)

private theorem ownerAtSelector {A : Sort*} (P : A → Prop) {observed named : A}
    (same : named=observed) (recorded : P observed) : P named := by
  cases same
  exact recorded

open Lean Meta Elab Term in
local elab "originalOwnerSelector% " origins:term:max equal:term:max : term => do
  let rows ← elabTerm origins none
  let identity ← elabTerm equal none
  let some selectorEquality ← whnfUntil (← inferType identity) ``Eq | throwError "expected the original selector"
  let #[domain, named, observed] := selectorEquality.getAppArgs | throwError "unexpected selector equality"
  forallBoundedTelescope (← inferType rows) (some 1) fun cs result => do
    let some words ← whnfUntil result ``Eq | throwError "expected the emitted owner's word equation"
    let #[carrier, left, right] := words.getAppArgs | throwError "unexpected emitted word"
    let family ← withLocalDeclD `sourceSelector domain fun s => do
      let rhs := right.replace fun e => if e == observed then some s else none
      let change := mkAppN words.getAppFn #[carrier,left,rhs]
      mkLambdaFVars #[s] change
    let out := mkAppN (mkConst ``ownerAtSelector selectorEquality.getAppFn.constLevels!) #[domain,family,observed,named,identity,mkAppN rows cs]
    mkLambdaFVars cs out

open Lean Meta Elab Term in
local elab "applyIssuedFields% " operation:term:max " [" values:term,* "]" : term => do
  let f ← elabTerm operation none
  return mkAppN f (← values.getElems.mapM fun v => elabTerm v none)

open Lean Meta Elab Term in
local elab "reportedGeometry% " part:ident report:term:max : term => do
  let fields := Expr.proj ``And 1 (← elabTerm report none)
  let next (p : Expr) := Expr.proj ``And 1 p
  let first (p : Expr) := Expr.proj ``And 0 p
  match part.getId with
  | `held => return first fields
  | `cables => return first (next fields)
  | `supplied => return first (next (next fields))
  | `banks => return next (next (next fields))
  | _ => throwError "expected the retained report, cable rows, supplied counts or bank addresses"

open Lean Meta Elab Term _root_.OAI.Computability.BorderVNP.Cube.Physical.NativeAssignments in
/-- The recorded route and the equality of owners supply every argument of
the reindexing. Use the original route indices verbatim. -/
elab "registeredOwnerAtReturn% " route:term:max owners:term:max : term => do
  let q ← elabTerm route none
  let eq ← elabTerm owners none
  RecordedApplication.fromEvidence ``Routed.atRegisteredOwner `names
    #[(`physical,q), (`names,eq)] fun evidence => do
    let some r ← whnfUntil (← inferType evidence[0]!) ``Routed |
      throwError "expected the original physical route"
    let some h ← whnfUntil (← inferType evidence[1]!) ``Eq |
      throwError "expected equality of the registered and resident owners"
    return (r.getAppArgs ++ #[h.getAppArgs[1]!] ++ evidence, [])

open Lean Meta Elab Term in
/-- Read the reported source, team, rows and the proposition attached to
each delivered bundle directly from their certificates. -/
local elab "registeredReportAtReturn% " packet:term:max owners:term:max : term => do
  let p ← elabTerm packet none
  let labels := mkProj ``And 0 p
  let same := mkProj ``And 0 (mkProj ``And 1 labels)
  let accepted := mkProj ``And 0 labels
  let original := mkProj ``And 1 p
  let ownerEq ← elabTerm owners none
  RecordedApplication.fromEvidence ``SameReportCells.atRegisteredSource `names
    #[(`same,same), (`accepted,accepted), (`original,original), (`names,ownerEq)] fun evidence => do
    let some rows ← whnfUntil (← inferType evidence[0]!) ``SameReportCells |
      throwError "expected the returned cell list"
    let some names ← whnfUntil (← inferType evidence[3]!) ``Eq |
      throwError "expected the owner equality"
    let columns := rows.getAppArgs.back!.getAppArgs
    unless columns.size ≥ 3 do throwError "missing physical source in the reported list"
    let source := columns[columns.size - 3]!
    let outcome ← forallBoundedTelescope (← inferType evidence[2]!) (some 2) (whnfType := true) fun xs target => do
      unless xs.size == 2 do throwError "expected a site and its original visit"
      if target.isApp && target.appArg! == xs[0]! && target.appFn!.isFVar then
        return target.appFn!
      mkLambdaFVars #[xs[0]!] target
    return (rows.getAppArgs ++ columns ++ source.getAppArgs ++ #[names.getAppArgs[1]!, outcome] ++ evidence, [])

open Lean in
/-- Instantiate a block of local definitions in order. This keeps the
specialized terms and drops the large repeated types of the local names. -/
private partial def applyReportLets (e : Expr) (values : Array Expr := #[]) : Expr :=
  match e with
  | .letE _ _ value body _ => applyReportLets body (values.push (value.instantiateRev values))
  | .mdata _ body => applyReportLets body values
  | _ => e.instantiateRev values

open Lean Meta Elab Term in
local elab "issuedReportResult% " a:term:max b:term:max c:term:max " with " final:term : term => do
  let tail ← elabTerm final none
  let mut out ← lambdaTelescope tail fun xs body =>
    mkLambdaFVars xs (applyReportLets body)
  for p in #[c,b,a] do
    let item ← elabTerm p none
    out := mkApp4 (mkConst ``And.intro) (← inferType item) (← inferType out) item out
  return out

-- Bind the original return values from the argument phase's quantifiers.
open Lean Meta Elab Term in
local elab "onReportInputs% " phase:term:max " with " names:ident+ " => " result:term : term => do
  let expression ← elabTerm phase none
  let rec abstractNext (i : Nat) (p : Expr) (inputs : Array Expr) : TermElabM Expr := do
    if bound : i < names.size then
      let .forallE _ domain rest visibility ← whnf p | throwError "expected a report-return input"
      withLocalDecl names[i].getId visibility domain fun value =>
        abstractNext (i+1) (rest.instantiate1 value) (inputs.push value)
    else
      let proof ← elabTerm result none
      mkLambdaFVars inputs (ShareCommon.shareCommon' (applyReportLets (← instantiateMVars proof)))
  abstractNext 0 expression #[]

open Lean Meta Elab Term in
local elab "inlineIssuedReport% " phase:term:max " in " block:term : term => do
  let report ← elabTerm phase (some (mkSort .zero))
  let fold ← SignedCalendarAt.prepareReportNames report
  let body ← elabTerm block none
  let term := applyReportLets (← instantiateMVars body)
  return term.replace fun t => fold[t]?

calendar_theorem SignedCalendarAt.frozenEmissionOnIssuedRows
    "On an original report return, the admitted source, its ordered rows and its retained
words determine the argument of every physically emitted sparse call on those rows." := fun
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool)
    (raw : CheckedBroadcast (planner₁).cube) (allowed : (elig(values,hist)) raw.val)
    (publication : cal.LookupReportPublicationAt oper qpos position chart reader chargeFit values h i hist claim raw allowed)
    (capacity : cal.LookupReportCapacityAt oper qpos position chart reader chargeFit values h i hist claim raw allowed)
    (opened : cal.LookupReportOpeningAt oper qpos position chart reader chargeFit values h i hist claim raw allowed)
    (deliveryAt : cal.LookupBundleDeliveryAt oper qpos position chart reader chargeFit values h i hist claim raw allowed) =>
  inlineIssuedReport%
      (cal.LookupReportArgumentsAt oper qpos position chart reader chargeFit values h i hist claim raw allowed) in
  let s := cal.frozenLookupAt oper qpos position chart reader chargeFit values h i hist claim raw allowed
  let frame := originalLookupFrame% s
  let phase := cal.LookupReportArgumentsAt oper qpos position chart reader chargeFit values h i hist claim raw allowed
  let ownerNames := (cal.frozenRegisteredResidentCoordinates oper.grid qpos position chart reader chargeFit values hist).1
  let receivedRows := onReturnedCalendar% s for SignedCalendarAt.frozenLookupPacketReports at [deliveryAt]
  let fields := onReturnedCalendar% s for SignedCalendarAt.frozenLookupReportFragmentRoom at [publication, capacity, opened]
  let owners := onReturnedCalendar% s for SignedCalendarAt.frozenLookupEmissionOwners at [publication, opened]
  let marker := onReturnedCalendar% s for SignedCalendarAt.frozenLookupReturnedSiteMarkers
  onReportInputs% phase with operands H delivery eqTab eqRow writer runs pins recv q endRows handoff observed good u same advance run seed alloc =>
    let opening := atReportedPrefix% opened [operands, H, delivery, eqTab, eqRow, writer, runs, pins, recv, q, endRows, handoff, observed]
    let z := frame.replay (cal.frozenRouteBlock chart reader chargeFit) operands
    let exterior := z.1
    let capacityAt := originalReportEvidence% capacity at [exterior, q.val]
    let packet := atReportedPrefix% receivedRows [operands, H, delivery, eqTab, eqRow, writer, runs, pins, recv, q, endRows, handoff, observed, good, u, same]
    let nativeOwnership := atReportedPrefix% owners [operands, H, delivery, eqTab, eqRow, writer, runs, pins, recv, q, endRows, handoff, observed]
    let frameAt := atReportedPrefix% fields [operands, H, delivery, eqTab, eqRow, writer, runs, pins, recv, q, endRows, handoff, observed]
    let labels := packet.1
    let mat := registeredOwnerAtReturn% q.val ownerNames
    let registered := registeredReportAtReturn% packet ownerNames
    let admitted := registered.1
    let inputRows := registered.2.1
    let restored := registered.2.2.1.trans labels.2.2
    let hosted := registered.2.2.2.1
    let selector : mat.1=q.val.1 := registered.2.2.2.2
    let studied := frameAt u advance run seed alloc rfl
    let kept := reportedGeometry% held studied
    let bankAxis := Fin.ofNat (cube.pred+1) (readCode (cube.pred+1) raw.val.1)
    let physical := physicalReportBank% (opening.2 u) bankAxis inputRows advance run seed alloc
    let head := (endRows.pub u 0).val
    let mem := readings run.val.2.2
    let f := FragmentRows.Layout.fromFrame head mem
    issuedReportResult% admitted inputRows kept with
    fun {fit : f.Fits w₁ mem} {cc : (planner₁).fragments.cells=f.cells}
      (e : FragmentRows.SparseEmission (planner₁) f run.val.2.2 fit cc)
      (first : Returns emitBucket (endRows.pub u) (endRows.macros u) run.val.2.1 run.val.2.2)
      (_bank : e.bank=first.val.2.1) (_memory : e.output=first.val.2.2) =>
    let entry := opening.2 u
    let placed := originalPaidPlacement% entry
    let markerAt := atReportedPrefix% marker [operands, u]
    let marked := markerAt.1
    let route := originalPaidRoute% s mat admitted
    let fragmentOrigins := nativeOwnership u advance run seed alloc rfl e
    let stop := cubeStopAtReportedEnd% (issuedField% endFit capacityAt)
    let fundedArgument := paidAtSelectedReturn% s route u advance run bankAxis
      (ExternalSew.freeBits wiring₁ i) marked (issuedField% ready entry) placed
    let observedCables := reportedGeometry% cables studied
    let cables := originalFundedCableRows% observedCables
    let counts := reportedGeometry% supplied studied
    let bases := reportedGeometry% banks studied
    let priced := applyIssuedFields% fundedArgument
      [(issuedField% primary kept), (originalHostedAtEntry% entry hosted), physical.1, physical.2.1,
       physical.2.2, fit, cc.symm, e, (originalOwnerSelector% fragmentOrigins selector), cables, counts, bases]
    restoredSparseEmission% restored priced stop

end Diagonal

end BorderVNP
end Computability
end OAI
