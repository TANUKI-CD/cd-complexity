-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
import OAI.Porting.LocalNotation
import OAI.Porting.Calendar
import Batteries.Tactic.OpenPrivate
import OAI.Computability.BorderVNP.DiagonalOriginalFundedPlacementReturn
import OAI.Computability.BorderVNP.DiagonalCalendarIssuedRowEmission
import OAI.Computability.BorderVNP.DiagonalCalendarBareOwnedHostWords
import OAI.Computability.BorderVNP.DiagonalCalendarLookupHostKeys
import OAI.Computability.BorderVNP.DiagonalCalendarSelectedHostPublication
import OAI.Computability.BorderVNP.DiagonalReturnedEntryPlacement
import OAI.Computability.BorderVNP.DiagonalSlottedReturnedReport

/-! # Funding the argument on the original installed source

The returned source supplies the actual words and slotted writer to the local
emission on that same report, including the public registers retained there.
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
set_option maxRecDepth 24000
set_option maxHeartbeats 24000000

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

private theorem storedAtPublicFrame {w base observed frame : ℕ}
    {published placed : VPVNP.BurstRAM.Memory w} {rows : List Packing.Directory.Row}
    (publicFrame : observed=frame) (stored : published=Packing.Directory.ISA.publish placed frame base rows) :
    published=Packing.Directory.ISA.publish placed observed base rows := by
  cases publicFrame
  exact stored

open Lean Meta Elab Term in
/-- Read the publication at the frame in this original operand. -/
local elab "storedAtOperand%" recorded:term:max frame:term:max : term => do
  let stored ← elabTerm recorded none
  let same ← elabTerm frame none
  let some supplied ← whnfUntil (← inferType stored) ``Eq | throwError "expected the stored directory"
  let some earlier ← whnfUntil supplied.getAppArgs[2]! ``Packing.Directory.ISA.publish
    | throwError "expected the actual directory publisher"
  let some frameEq ← whnfUntil (← inferType same) ``Eq | throwError "expected the original public frame"
  let #[w, placed, head, base, rows] := earlier.getAppArgs | throwError "unexpected directory publisher indices"
  return mkAppN (Lean.mkConst ``storedAtPublicFrame)
    #[w, base, frameEq.getAppArgs[1]!, head, supplied.getAppArgs[1]!, placed, rows, same, stored]

open Lean Meta Elab Term RoutingISA.Evaluator RoutingISA.SignedTaskArena in
private def slotReceiptArguments (writer same published held : Expr) : MetaM (Array Expr × List Level) := do
  let some slots ← whnfUntil (← inferType writer) ``SlottedWriter | throwError "expected the original slots"
  let some framed ← whnfUntil (← inferType held) ``ReportWords | throwError "expected held report words"
  let some address ← whnfUntil (← inferType same) ``Eq | throwError "expected the realized public registers"
  let some output ← whnfUntil (← inferType published) ``Eq | throwError "expected the published directory"
  return (slots.getAppArgs ++ framed.getAppArgs ++
    #[address.getAppArgs[1]!, output.getAppArgs[1]!, writer, same, published, held], slots.getAppFn.constLevels!)

open Lean Meta Elab Term RoutingISA.Evaluator in
/-- Pair the selected source writer with the report's retained public memory. -/
local elab "slotsOnReportedWords%" writer:term:max same:term:max stored:term:max held:term:max : term => do
  let supplied := #[(`writer, ← elabTerm writer none), (`publicEq, ← elabTerm same none),
    (`stored, ← elabTerm stored none), (`held, ← elabTerm held none)]
  RecordedApplication.fromEvidence ``SlottedWriter.onReportReturn `held supplied
    fun args => slotReceiptArguments args[0]! args[1]! args[2]! args[3]!

open Lean Meta Elab Term DiagonalTallyCellReports in
/-- The frame supplies the section and ready proof at each team.
The allocation supplies the layout and the ordered report cells. -/
local elab "recordedHostAt% " fn:term:max opened:term:max receipt:term:max
    " [" ids:ident,* "]" : term => do
  let locate ← elabTerm fn none
  let entries := mkProj ``And 1 (← elabTerm opened none)
  let same := mkProj ``And 0 (mkProj ``And 1 (← elabTerm receipt none))
  let values ← ids.getElems.mapM fun id => do
    let x ← getFVarFromUserName id.getId
    addTermInfo' id x
    return x
  let #[mat,i,endRows,u,advance,run,axis,seed,alloc,physical] := values |
    throwError "missing a physical host operand"
  let some assigned ← whnfUntil (← inferType alloc) ``ReportAllocation |
    throwError "expected the issued report's allocation"
  let #[_,_,_,chart,rows,_] := assigned.getAppArgs | throwError "unexpected allocation indices"
  let (sections,ready) ← forallBoundedTelescope (← inferType entries) (some 1)
      (whnfType := true) fun xs _ => do
    let #[t] := xs | throwError "missing physical team"
    let ok ← mkProjection (mkApp entries t) `ready
    let some head ← whnfUntil (← inferType ok) ``OpenSuffix.Ready |
      throwError "missing a ready control entry"
    return (← mkLambdaFVars xs head.getAppArgs[0]!, ← mkLambdaFVars xs ok)
  let incoming ← exprToSyntax (mkApp entries u)
  let placed ← elabTerm (← `(originalPaidPlacement% $incoming)) none
  return mkAppN locate #[mat,i,endRows,u,advance,run,sections,ready,placed,axis,
    chart,rows,same,seed,alloc,physical]

open Lean Meta Elab Term in
local elab "keptAtReturn% " receipt:term:max : term =>
  return mkProj ``And 0 (mkProj ``And 1 (mkProj ``And 1 (← elabTerm receipt none)))

open Lean Meta Elab Term RoutingISA.Evaluator RoutingISA.SignedTaskArena in
/-- Supply the private row and typeclass parameters recorded by the selected
writer and its retained report to the already prepared call. -/
local elab "finishSubmittedRows%" reached:ident memory:term:max
    slot:term:max report:term:max observation:term:max : term => do
  let original ← getFVarFromUserName reached.getId
  addTermInfo' reached original
  let remaining := mkProj ``And 1 (mkProj ``And 1 (mkProj ``And 1 original))
  let writer ← elabTerm slot none
  let kept ← elabTerm report none
  let studied ← elabTerm observation none
  let cables := mkProj ``And 0 (mkProj ``And 1 (mkProj ``And 1 studied))
  let some slots ← whnfUntil (← inferType writer) ``SlottedWriter | throwError "expected the returned writer"
  let some held ← whnfUntil (← inferType kept) ``ReportWords | throwError "expected its retained words"
  let #[_, _, _, _, _, pins, _, placed, rawBase, sites, sitesFinite, hosts, indices, widths] := slots.getAppArgs
    | throwError "unexpected original slotted writer parameters"
  let #[_, _, _, written, _, _] := held.getAppArgs | throwError "unexpected original report word parameters"
  let stored ← elabTerm memory none
  let some witness ← whnfUntil (← inferType stored) ``Exists |
    throwError "expected the memory at this report"
  let args := witness.getAppArgs.push stored
  let memoryAt := mkAppN (mkConst ``Classical.choose witness.getAppFn.constLevels!) args
  let data := mkAppN (mkConst ``Classical.choose_spec witness.getAppFn.constLevels!) args
  let rows := #[memoryAt, mkProj ``And 0 data, mkProj ``And 1 (mkProj ``And 1 data),
    rawBase, placed, written, sites, sitesFinite, hosts, indices, widths, pins]
  forallBoundedTelescope (← inferType remaining) (some 6) (whnfType:=true) fun emission _ => do
    unless emission.size == 6 do throwError "expected the original emitter and its three return equations"
    let reader := mkAppN (mkAppN remaining emission) rows
    let completed ← fundedRowsWithRecordedSlots reader cables writer kept
    mkLambdaFVars emission completed

open private applyReportLets from OAI.Computability.BorderVNP.DiagonalCalendarIssuedRowEmission

open Lean Meta Elab Term in
/-- Close the return inputs together, after substituting the actual
receipt for its local name. -/
local elab "openIssuedReport% " family:term:max " with " names:ident+
    " as " receipt:ident " => " proof:term : term => do
  let op ← elabTerm family none
  let rec loop (i : Nat) (p : Expr) (xs : Array Expr) : TermElabM Expr := do
    if h : i < names.size then
      let .forallE _ dom cod bi ← whnf p | throwError "expected an original report input"
      withLocalDecl names[i].getId bi dom fun x =>
        loop (i+1) (cod.instantiate1 x) (xs.push x)
    else
      let actual := mkAppN op xs
      withLetDecl receipt.getId p actual fun v => do
        let term ← elabTerm proof none
        let body := applyReportLets (← instantiateMVars term)
        mkLambdaFVars xs (ShareCommon.shareCommon' (body.replaceFVar v actual))
  loop 0 (← inferType op) #[]

open Lean Meta Elab Term in
local elab "onIssuedRows% " block:term : term => do
  let body ← elabTerm block none
  return applyReportLets (← instantiateMVars body)

calendar_theorem SignedCalendarAt.frozenLookupArgumentEmission
    "The true argument emitter on every independent matching return has the original
private bytes and a funded evaluator for every emitted owner row." := fun
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool)
    (raw : CheckedBroadcast (planner₁).cube) (allowed : (elig(values,hist)) raw.val)
    (publication : cal.LookupReportPublicationAt oper qpos position chart reader chargeFit values h i hist claim raw allowed)
    (capacity : cal.LookupReportCapacityAt oper qpos position chart reader chargeFit values h i hist claim raw allowed)
    (opened : cal.LookupReportOpeningAt oper qpos position chart reader chargeFit values h i hist claim raw allowed)
    (deliveryAt : cal.LookupBundleDeliveryAt oper qpos position chart reader chargeFit values h i hist claim raw allowed) =>
  onIssuedRows%
  let program := cal.frozenEmissionOnIssuedRows oper qpos position chart reader chargeFit values h i hist claim
    raw allowed publication capacity opened deliveryAt
  let selected := cal.frozenLookupAt oper qpos position chart reader chargeFit values h i hist claim raw allowed
  let host := cal.originalBareOwnedHostFamily oper qpos position chart reader chargeFit values h i hist claim raw allowed
  let addresses := cal.frozenLookupHostKeys oper qpos position chart reader chargeFit values h i hist claim raw allowed
  let locate := cal.frozenHostReportAtCells oper.grid qpos position chart reader chargeFit values hist
  let names := (cal.frozenRegisteredResidentCoordinates oper.grid qpos position chart reader chargeFit values hist).1
  let axis := Fin.ofNat (cube.pred+1) (BorderVNP.Cube.Physical.readCode (cube.pred+1) raw.val.1)
  let reportFrames := onReturnedCalendar% selected for SignedCalendarAt.frozenLookupReportFragmentRoom at [publication, capacity, opened]
  openIssuedReport% program with operands H delivery eqTab eqRow writer runs pins recv q
      endRows handoff observed good u same advance run seed alloc as originalReturn =>
    let opening := atReportedPrefix% opened
      [operands, H, delivery, eqTab, eqRow, writer, runs, pins, recv, q, endRows, handoff, observed]
    let z := (originalLookupFrame% selected).replay (cal.frozenRouteBlock chart reader chargeFit) operands
    let published := originalReportEvidence% publication at [z.1]
    let limits := originalReportEvidence% capacity at [z.1, q.val]
    let physical := applyBareFamily% host at
      [operands,H,delivery,eqTab,eqRow,writer,runs,pins,recv,q,endRows,handoff,observed,published,limits,opening]
    let mat := registeredOwnerAtReturn% q.val names
    let mem := recordedHostAt% locate opening originalReturn
      [mat, i, endRows, u, advance, run, axis, seed, alloc, physical]
    let exterior := z.1
    let native := atReportedPrefix% addresses [exterior, u]
    let slot := Classical.choice native.2.2.1
    let kept := keptAtReturn% originalReturn
    let frameAt := atReportedPrefix% reportFrames
      [operands,H,delivery,eqTab,eqRow,writer,runs,pins,recv,q,endRows,handoff,observed]
    let measured := frameAt u advance run seed alloc rfl
    let pubEq := (handoff.pub u).trans (runs u).1
    let stored := storedAtOperand% native.2.1 (cal.frozenSites_frame oper.grid qpos position chart reader chargeFit u)
    let installed := slotsOnReportedWords% slot pubEq stored kept
    finishSubmittedRows% originalReturn mem installed.1 installed.2 measured

end Diagonal

end BorderVNP
end Computability
end OAI
