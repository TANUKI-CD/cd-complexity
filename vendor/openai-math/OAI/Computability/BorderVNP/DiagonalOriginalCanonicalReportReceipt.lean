-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
import OAI.Porting.Calendar
import OAI.Computability.BorderVNP.DiagonalOriginalReportPhysicalRead
import OAI.Computability.BorderVNP.DiagonalSelectedReachedPacket
import OAI.Computability.BorderVNP.DiagonalFundedReportWordPlacement
import OAI.Computability.BorderVNP.DiagonalCalendarCanonicalEntryOnOriginalReports
import OAI.Computability.BorderVNP.DiagonalCalendarReportWordsOnOriginalReports
import OAI.Computability.BorderVNP.DiagonalReturnedEntryPlacement
import OAI.Computability.BorderVNP.DiagonalCalendarCheckedOperation

/-! # The signed report of each original team at the original canonical directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal
open Lean Meta Elab Term RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open DiagonalTallyCellReports FiniteEvaluator
set_option maxHeartbeats 10000000
set_option maxRecDepth 22000
set_option cleanup.letToHave false

open Lean Meta Elab Term in
/-- Read the original site, layout, cursor and bank from the same attained
control and allocation before transporting the signed words to the canonical directory. -/
local elab "attainedNativeReport% " raw:term:max ready:term:max
    place:term:max prepared:term:max allocated:term:max : term => withoutErrToSorry do
  let source ← elabTerm raw none
  let control ← elabTerm ready none
  let placement ← elabTerm place none
  let seed ← elabTerm prepared none
  let allocation ← elabTerm allocated none
  let some opened ← whnfUntil (← inferType control) ``OpenSuffix.Ready |
    throwError "expected the original opened control"
  let some scan ← whnfUntil opened.getAppArgs[0]! ``RoutingISA.SignedTaskArena.Layout.openInputs |
    throwError "expected the physical bundle headers and owners"
  let #[_, _, _, offsets, ctl, live, ports, bundles, bits, homes, headers] := scan.getAppArgs |
    throwError "unexpected original report opening"
  let some input ← whnfUntil (← inferType seed) ``PreparedReportInput |
    throwError "expected the prepared original cells"
  let #[_, layout, _, _, rows, cursor, width] := input.getAppArgs |
    throwError "unexpected prepared report row"
  let some bank ← whnfUntil (← inferType allocation) ``ReportAllocation |
    throwError "expected the allocated original cell bank"
  let native := mkAppN source #[bundles, bits, offsets, ctl, live, ports, homes, headers, control,
    placement, layout, rows, cursor, width, seed, bank.getAppArgs[2]!, allocation]
  let address ← whnf (← inferType native)
  let some eq ← whnfUntil address.bindingDomain! ``Eq | throwError "expected the original bank address"
  return mkApp native (← mkEqRefl eq.getAppArgs[1]!)

private def canonicalWords (transport received : Expr) : MetaM Expr := do
  let some recorded ← whnfUntil (← inferType received) ``RoutingISA.SignedTaskArena.ReportWords |
    throwError "expected the returned report words"
  let #[_, frame, _, written, output, signed] := recorded.getAppArgs |
    throwError "unexpected original returned word coordinates"
  return mkAppN transport #[frame, written, output, signed]

private def reportedWordsAtOriginalCells : MetaM Expr :=
  SignedCalendarAt.withCheckedRouteOperands ``SignedCalendarAt.routeInputsOnOriginalReports fun inputs _ => do
    let found := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.reportedCandidateOnOriginalReports) inputs
    let words := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.reportWordsOnOriginalReports) inputs
    forallBoundedTelescope (← inferType words) (some 2) fun pair _ => do
      let #[f, u] := pair | throwError "expected the original field and its team"
      let observedField := mkApp found f
      let reached := mkProj ``And 0 observedField
      let chooseSpec (h : Expr) : MetaM Expr := do
        let some ex ← whnfUntil (← inferType h) ``Exists |
          throwError "expected a witness for the attained report"
        return mkAppN (mkConst ``Classical.choose_spec ex.getAppFn.constLevels!) (ex.getAppArgs.push h)
      let bank ← chooseSpec reached
      let digits ← chooseSpec bank
      let some choices ← whnfUntil (← inferType digits) ``Nonempty |
        throwError "expected the original report candidate"
      let C := mkAppN (mkConst ``Classical.choice choices.getAppFn.constLevels!)
        (choices.getAppArgs.push digits)
      let opened ← mkProjection C `opened
      let control := mkApp (mkProj ``And 1 opened) u
      let raw := mkProj ``And 1 (mkAppN words pair)
      let result ← TermElabM.run' do
        let entry ← exprToSyntax control
        let ready ← exprToSyntax (← mkProjection control `ready)
        let placed ← withoutErrToSorry <| elabTerm (← `(originalPaidPlacement% $entry)) none
        let candidate ← exprToSyntax C
        let reachedVisit ← exprToSyntax (mkProj ``And 1 observedField)
        let team ← exprToSyntax u
        let receipt ← withoutErrToSorry <| elabTerm (← `(preparedOnAttainedOwner% $candidate $reachedVisit $team)) none
        synthesizeSyntheticMVarsNoPostponing
        let (source, allocation) ← attainedOriginalReportOperands (← instantiateMVars receipt)
        let home ← exprToSyntax source
        let banks ← exprToSyntax allocation
        let observed ← exprToSyntax raw
        let position ← exprToSyntax placed
        let returned ← withoutErrToSorry <| elabTerm (← `(attainedNativeReport% $observed $ready $position $home $banks)) none
        synthesizeSyntheticMVarsNoPostponing
        instantiateMVars returned
      mkLambdaFVars pair result

local elab "reportedWordsAtOriginalCells%" : term => reportedWordsAtOriginalCells

set_option maxHeartbeats 22000000 in
calendar_theorem SignedCalendarAt.receivedWordsOnOriginalReports
    "The report words on the original physical frame, at the bank in the
attained allocation of this field and team." := reportedWordsAtOriginalCells%

local elab "canonicalAtOriginalCells%" : term =>
  SignedCalendarAt.withCheckedRouteOperands ``SignedCalendarAt.routeInputsOnOriginalReports fun inputs _ => do
    let received := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.receivedWordsOnOriginalReports) inputs
    let slots := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.canonicalEntryOnOriginalReports) inputs
    forallBoundedTelescope (← inferType received) (some 2) fun pair _ => do
      let slot := mkAppN slots pair
      let canon := mkProj ``And 1 (mkProj ``And 1 (mkProj ``And 1 slot))
      mkLambdaFVars pair (← canonicalWords canon (mkAppN received pair))

set_option maxHeartbeats 22000000 in
calendar_theorem SignedCalendarAt.canonicalAtOriginalCells
    "Convert raw report words to the canonical directory, with the frame,
result and signed bit fixed by the returned native words." := canonicalAtOriginalCells%

local elab "encodedWordsAtOriginalCells%" : term =>
  SignedCalendarAt.withCheckedRouteOperands ``SignedCalendarAt.routeInputsOnOriginalReports fun inputs _ => do
    let received := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.receivedWordsOnOriginalReports) inputs
    let convert := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.canonicalAtOriginalCells) inputs
    forallBoundedTelescope (← inferType received) (some 2) fun pair _ => do
      mkLambdaFVars pair (mkApp (mkAppN convert pair) (mkAppN received pair))

set_option maxHeartbeats 22000000 in
calendar_theorem SignedCalendarAt.encodedWordsOnOriginalReports
    "The signed original sparse report at each field and team, with its
actual original cells and bank written into the canonical directory." := encodedWordsAtOriginalCells%

end Diagonal

end BorderVNP
end Computability
end OAI
