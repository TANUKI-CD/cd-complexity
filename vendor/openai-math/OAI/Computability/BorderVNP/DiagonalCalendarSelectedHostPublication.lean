-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.Calendar
import OAI.Porting.LocalNotation
import OAI.Computability.BorderVNP.DiagonalExternalFragmentPlacedOrder
import OAI.Computability.BorderVNP.DiagonalCalendarOwnedHostWordsType
import OAI.Computability.BorderVNP.DiagonalOriginalOwnedLow
import OAI.Computability.BorderVNP.DiagonalCalendarPlannerTask
import OAI.Computability.BorderVNP.DiagonalRoutedProposalGeometry
import OAI.Computability.BorderVNP.DiagonalCalendarPhysicalLookup
import OAI.Computability.BorderVNP.DiagonalSelectedHostFrameTerm
import OAI.Computability.BorderVNP.DiagonalHostPublicationAtSiteTerm

-- OAI/Computability/BorderVNP/DiagonalCalendarHostReportAtCells.lean
section

/-! # The chosen native report on the original calendar's host cells -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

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
local_atom "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local_atom "x₁" => fun _ : Unit => false

local_atom "selectedSites" => cal.frozenSites grid qpos position chart reader chargeFit
local_atom "table₁" => (located₁).raw.reserve ceiling₁
local_atom "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local_atom "fresh₁" => (initial₁).next+7*(directory₁).candidates
local_atom "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit

local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
set_option cleanup.letToHave false
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

open RoutingISA.Evaluator.SignedPrep RoutingISA.SignedTaskArena GeometryFrameEncoding
open PackedHistoryCircuit CellMacro.Generator RoutingISA.CompactMachine
open BorderVNP.Cube.Physical.NativeAssignments Packing.RoutingOutputs
open DiagonalTallyCellReports DiagonalTallyAllocation FiniteEvaluator

local_atom "planner₁" => cal.frozenPlannerTask grid qpos position chart reader chargeFit

private abbrev reportRoute {A : Type*} (_ : A → Prop) := A

open Lean Meta Elab Term in
/-- The allocation and the prepared seed fix all five implicit arguments
of the lift. Preserve these exact arguments and let the kernel check the
two definitional equalities about the bank. -/
local elab "liftAtOriginalCells% " callee:ident route:term:max pin:term:max rows:term:max
    team:term:max cutSyntax:term:max headers:term:max proof:term:max location:term:max
    allocation:term:max prepared:term:max words:term:max : term => do
  let read (s : Term) := elabTerm s none
  let lift ← elabTerm (← `(@$callee)) none
  let joint := mkAppN lift #[← read route, ← read pin, ← read rows, ← read team]
  let .forallE _ typ _ _ ← whnf (← inferType joint) | throwError "expected the observed report cut"
  let cut ← elabTerm cutSyntax (some typ)
  let alloc ← read allocation
  let seed ← read prepared
  synthesizeSyntheticMVarsNoPostponing
  let some a ← whnfUntil (← inferType (← instantiateMVars alloc)) ``ReportAllocation |
    throwError "expected an original report allocation"
  let #[before,after,banks,_,_,cursor] := a.getAppArgs | throwError "unexpected bank layout"
  let some data ← whnfUntil (← inferType (← instantiateMVars seed)) ``PreparedReportInput |
    throwError "expected the original prepared report"
  let ready := mkAppN joint #[cut, ← read headers, before, after, banks, cursor, data.getAppArgs.back!,
    ← read proof, ← read location, alloc, seed]
  let atBank (t : Expr) : MetaM Expr := do
    let .forallE _ eqn _ _ ← whnf (← inferType t) | throwError "expected the original bank coordinate"
    let some (_,lhs,_) := eqn.eq? | throwError "expected a bank equality"
    return mkApp t (← mkEqRefl lhs)
  return mkApp (← atBank (← atBank ready)) (← read words)

set_option cleanup.letToHave false in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 16000000 in
calendar_theorem SignedCalendarAt.frozenHostReportAtCells
    "At one real returned report, transfer its chosen local rows to the W rows of the
same route, while leaving every other team at its original owned host memory." := fun
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F) (hist : history(values)) =>
  let lift := cal.frozenLiftHostReport grid qpos position chart reader chargeFit values hist
  let src := cal.issuedReportSourceAt grid qpos position chart reader chargeFit values hist
    (fun t => ((selectedSites).publicWords t 0).val)
  let control := controlsBase origin₁ (planner₁).cube.cables (planner₁).cube.cells (dir₁).entries
    ((dir₁).teams*(dir₁).sites)
  fun (v : reportRoute src.pins) (input : Fin pins₁ → Bool) (owned : BorderVNP.Cube.TeamRows.Returns (Fin (R₁+1)) (planner₁).cube w₁)
      (u : Fin (R₁+1)) (advance : Returns SignedPrep.controls (owned.pub u) (owned.macros u) (owned.finalRegs u) (owned.output u))
      (run : Returns prepareCellReports (owned.pub u) (owned.macros u) advance.val.2.1 advance.val.2.2)
      (sections : Fin (R₁+1) → OpenSuffix.Inputs)
      (ready : ∀ t, OpenSuffix.Ready (sections t) (owned.pub t 0).val (readings (owned.output t)) w₁)
      (placed : OpenSuffix.Placement (sections u) (planner₁).cube (planner₁).before (owned.pub u 0).val
        (readings (owned.output u)))
      (axis : Fin (cube.pred+1)) {localChart : ReportLayout} {cells : List (ReportCell localChart)}
      (same : SameReportCells cells (src.cells v u))
      (seed : PreparedReportInput (owned.pub u) advance.val.2.2 cells (planner₁).after.reportCursor (dir₁).description)
      (alloc : ReportAllocation (planner₁).before (planner₁).after
        ((planner₁).cube.cellWriter ((selectedSites).publicWords u 0).val control axis) localChart cells (planner₁).after.reportCursor)
      (host : cal.OwnedHostWords grid qpos position chart reader chargeFit values hist v input owned) =>
    liftAtOriginalCells% lift v input owned u ⟨advance,run⟩ sections ready placed
      (same.source_allocation alloc) (same.source_seed seed) host

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarSelectedHostPublication.lean
section

/-! # Physical publication at every candidate admitted by an original calendar -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term TeamContraction

private def inputPosition (fields : Array Expr) (key : Name) : MetaM Nat := do
  let some pos ← fields.findIdxM? (fun x => do return (← x.fvarId!.getUserName).eraseMacroScopes == key) |
    throwError "missing original calendar input {key}"
  return pos

private def atSelected (model value : Expr) (field : Name) : Expr :=
  mkAppN (Lean.mkConst field model.getAppFn.constLevels!) (model.getAppArgs.push value)

/-- Bind the submitted wire and equal declared header, its initial frame, and the
actual selected sites on that frame, preserving the implicit public arguments. -/
private def bindOriginalFrame (sites : Expr) (next : Expr → TermElabM Expr) : TermElabM Expr := do
  let rec bind (names : List Name) (family type : Expr) : TermElabM Expr := do
    match names with
    | [] => withLocalDeclD `s family fun selected => do
      mkLambdaFVars #[selected] (← next selected)
    | name :: rest =>
      let .forallE _ domain codomain _ ← whnf type | throwError "missing original wire, extent or initial frame"
      withLocalDecl name .implicit domain fun item => do
        let tail ← bind rest (mkApp family item) (codomain.instantiate1 item)
        mkLambdaFVars #[item] tail
  bind [`wire,`extent,`frame] sites (← inferType sites)

private def calibratedPublication : TermElabM Expr := do
  let lookup ← mkConstWithLevelParams ``SignedCalendarAt.frozenLookupAt
  forallTelescopeReducing (← inferType lookup) fun original _ => do
    let prototype := mkAppN lookup original
    let some model ← whnfUntil (← inferType prototype) ``PreparationFrame.SelectedLookupSites |
      throwError "expected the original calendar's registered lookup"
    let decl ← getConstInfo ``PreparationFrame.SelectedLookupSites
    let field := fun name => do
      forallTelescope decl.type fun ps _ => do
        return model.getAppArgs[← inputPosition ps name]!
    let some planner ← whnfUntil (← field `task) ``SignedCalendarAt.frozenPlannerTask |
      throwError "expected the original calibrated planner task"
    let data ← planner.getAppArgs.mapM exprToSyntax
    let plannerSyntax ← `(@SignedCalendarAt.frozenPlannerTask $data*)
    let oper := original[← inputPosition original `oper]!
    let routing ← exprToSyntax (← mkProjection oper `routing)
    let values ← exprToSyntax original[← inputPosition original `values]!
    let hist ← exprToSyntax original[← inputPosition original `hist]!
    let family := atSelected model prototype ``PreparationFrame.SelectedLookupSites.SitesAt
    let allSites ← bindOriginalFrame family fun selected => do
      let some actual ← whnfUntil (← inferType selected) ``PreparationFrame.SelectedLookupSites |
        throwError "expected the sites recorded on the declared original frame"
      let sites := atSelected actual selected ``PreparationFrame.SelectedLookupSites.returnedSite
      forallBoundedTelescope (← inferType sites) (some 2) fun here _ => do
        unless here.size==2 do throwError "expected the recorded exterior and team"
        let s ← exprToSyntax selected
        let x ← exprToSyntax here[0]!
        let u ← exprToSyntax here[1]!
        let recorded ← elabTerm (← `(nativeHostPublicationAt% $plannerSyntax $routing $values $hist $s $x $u)) none
        synthesizeSyntheticMVarsNoPostponing
        let physical ← instantiateMVars (mkProj ``And 1 recorded)
        if physical.hasMVar || physical.hasSorry then throwError "unresolved native publication data"
        mkLambdaFVars here physical
    return ← mkLambdaFVars original allSites

local elab "originalCalendarPublication%" : term => calibratedPublication

set_option cleanup.letToHave false in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
calendar_theorem SignedCalendarAt.frozenSelectedHostPublication
    "At every registered selection of this actual numerical calendar, the original
header, packet memory and signed pin are published on its recorded physical state." := originalCalendarPublication%

end Diagonal

end BorderVNP
end Computability
end OAI

end
