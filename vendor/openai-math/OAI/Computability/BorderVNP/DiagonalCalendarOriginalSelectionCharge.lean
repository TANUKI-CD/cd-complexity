-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
import OAI.Porting.Calendar
import OAI.Computability.BorderVNP.DiagonalCalendarOriginalSelectionArgument
import OAI.Computability.BorderVNP.DiagonalCalendarOriginalSelectionWriter
import OAI.Computability.BorderVNP.DiagonalCalendarOriginalReportOperation
import OAI.Computability.BorderVNP.DiagonalNativeSavedPlacement

/-! # Charging a funded emission on its original selected frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta RoutingISA RoutingISA.FragmentRows

set_option cleanup.letToHave false
set_option maxRecDepth 22000
set_option maxHeartbeats 10500000

private def routeCheckBinder : Expr → Option Nat
  | .forallE name _ body _ =>
    if name == `valid then some 1 else (routeCheckBinder body).map Nat.succ
  | .mdata _ body => routeCheckBinder body
  | _ => none

/-- Count the calendar parameters through the family's own returned route
checker. The field and the selected site are its subsequent inputs. -/
def SignedCalendarAt.originalSelectionParameters (statement : Expr) : MetaM Nat := do
  let some size := routeCheckBinder (← whnf statement)
    | throwError "expected the original signed route checker"
  return size

private def nextReportInput (operation : Expr) : MetaM Expr := do
  let .forallE _ ty _ _ ← whnf (← inferType operation)
    | throwError "expected another original report input"
  return ty

/-- The home table in the physical report determines the number of bundles. -/
private def reportBundles (argument : Expr) : MetaM Expr := do
  forallBoundedTelescope (← inferType argument) (some 2) fun args _ => do
    let .forallE _ key _ _ ← whnf (← inferType args[1]!)
      | throwError "expected the home table of the issued bundles"
    let some count ← whnfUntil key ``Fin | throwError "expected a bounded bundle index"
    return count.getAppArgs.back!

private def nativeWindow (finding : Expr) : MetaM Expr := do
  let choose (name : Name) (h : Expr) : MetaM Expr := do
    let some ex ← whnfUntil (← inferType h) ``Exists | throwError "expected a report witness"
    return mkAppN (mkConst name ex.getAppFn.constLevels!) (ex.getAppArgs.push h)
  let assignments ← choose ``Exists.choose_spec finding
  let observed ← choose ``Exists.choose_spec assignments
  choose ``Exists.choose (mkProj ``And 1 observed)

/-- Read the report parameters and the four coordinates from their
native records. Supply the measured window directly, keeping the
application at the original frame and rate. -/
private def transportWindow (d coordinates rate measured : Expr) : MetaM Expr := do
  let some source ← whnfUntil (← inferType measured) ``Evaluator.PinStart.PublishedArgumentWindow
    | throwError "expected a measured argument window"
  let some report ← whnfUntil (← inferType d) ``EmittedReport
    | throwError "expected the original report"
  let some (_,budget,charge) := (← whnf (← inferType rate)).eq?
    | throwError "expected the post rate equality"
  let some (_,_,tuple) := (← whnf (← inferType coordinates)).eq?
    | throwError "expected the emitted report coordinates"
  let pair (x : Expr) := do
    let some p ← whnfUntil x ``Prod.mk | throwError "expected a registered pair"
    return (p.getAppArgs[2]!,p.getAppArgs[3]!)
  let (decl,t) ← pair tuple
  let (label,t) ← pair t
  let (recv,incoming) ← pair t
  let fn ← mkConstWithLevelParams ``EmittedReport.windowFromNative
  forallTelescope (← inferType fn) fun vars _ => do
    let some i ← vars.findIdxM? (fun x => return (← x.fvarId!.getUserName) == `d)
      | throwError "missing the emitted report binder"
    let formal := (← inferType vars[i]!).getAppArgs
    let native := (← inferType vars.back!).getAppArgs
    let args ← vars.mapM fun x => do
      if let some j := formal.idxOf? x then return report.getAppArgs[j]!
      match ← x.fvarId!.getUserName with
      | `d => return d
      | `coordinates => return coordinates
      | `rate => return rate
      | `budget => return budget
      | `charge => return charge
      | `decl => return decl
      | `label => return label
      | `recv => return recv
      | `incoming => return incoming
      | `window => return measured
      | `X =>
        let some j := native.idxOf? x | throwError "missing the native width"
        return source.getAppArgs[j]!
      | key => throwError "missing native report operand {key}"
    return mkAppN fn args

/-- Use the emitted packet's own open header, prepared layout, sparse emitter
and returned memory in the measured argument. The result is the source
window on the same packet for which the writer issues the final charge. -/
private def payReturnedReport (argument writer directory request pay : Expr)
    (prepared : Option Expr) : MetaM Expr := do
  let bundles ← reportBundles argument
  forallBoundedTelescope (← inferType pay) (some 4) fun schema _ => do
    let receive := mkAppN pay (schema.push bundles)
    withLocalDeclD `d (← nextReportInput receive) fun d => do
      let issued ← mkProjection d `issued
      let report := mkAppN argument #[← mkProjection issued `headerBits, ← mkProjection d `home,
        ← mkProjection issued `header, ← mkProjection issued `ready]
      withLocalDeclD `reported (← nextReportInput report) fun reported => do
        let finding := mkAppN report #[reported, ← mkProjection d `fit, ← mkProjection d `cells,
          ← mkProjection d `emission, ← mkProjection d `output_eq]
        let atReport := mkApp receive d
        withLocalDeclD `coordinates (← nextReportInput atReport) fun coordinates => do
          let args := schema ++ #[d, reported, coordinates]
          let some prior := prepared | do
            let rate := mkProj ``And 1 (mkProj ``And 1 (mkProj ``Subtype 1 request))
            return ← mkLambdaFVars args (← transportWindow d coordinates rate (← nativeWindow finding))
          let window := mkAppN prior args
          let charge := mkApp2 atReport coordinates window
          withLocalDeclD `layout (← nextReportInput charge) fun layout => do
            let owner := mkApp2 charge layout directory
            forallBoundedTelescope (← inferType owner) (some 3) fun rows _ => do
              let some writers ← whnfUntil (← inferType writer) ``Nonempty |
                throwError "expected the published field writer"
              let chosen := mkAppN (mkConst ``Classical.choice writers.getAppFn.constLevels!)
                (writers.getAppArgs.push writer)
              let proof := mkApp (mkAppN owner rows) chosen
              mkLambdaFVars (schema ++ #[d,reported,coordinates,layout] ++ rows) proof

/-- Supply the original executable grid, selected frame and actual post rate
at all the parameters of the returned argument theorem. -/
private def chargeOnReturnedSelection (prepared : Option Expr) : MetaM Expr := do
  let argument ← mkConstWithLevelParams ``SignedCalendarAt.argumentOnOriginalSelection
  let initial ← inferType argument
  let count ← SignedCalendarAt.originalSelectionParameters initial
  forallBoundedTelescope initial (some count) fun inputs _ => do
    let some channel ← inputs.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `oper)
      | throwError "missing the operative native execution"
    let oper := inputs[channel]!
    let valid := inputs.back!
    let native ← forallBoundedTelescope (← inferType valid) (some 3) fun _ result => do
      let some checked ← whnfUntil result ``SignedCalendarAt.FrozenRouteChecks
        | throwError "expected the source pin, history and subtotal checks"
      let args := checked.getAppArgs
      return (args.extract 0 (args.size-3)).push valid
    let mut route := (← getConstInfo ``SignedCalendarAt.FrozenRouteChecks).type
    let mut operative := native
    for i in [:native.size-1] do
      if route.bindingName! == `grid then operative := operative.set! i oper
      route := route.bindingBody!
    let funded := native.pop ++ #[← mkProjection oper `post,valid]
    let payments := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.chargeReportOnOriginal) funded
    let requests := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.issuedPlannerPostOperands) funded
    let writers := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.publishedWriterOnOriginalSelectionOfCandidates) operative
    let physical := mkAppN argument inputs
    withLocalDeclD `f (← nextReportInput writers) fun f => do
      withLocalDeclD `selected (← nextReportInput (mkApp writers f)) fun selected => do
        let source := mkApp2 writers f selected
        let directory ← mkProjection (← mkProjection selected `projection) `directory
        withLocalDeclD `u (← nextReportInput source) fun u => do
          let proof ← payReturnedReport (mkAppN physical #[f,selected,u]) (mkApp source u) directory
            (mkApp2 requests f u) (mkApp2 payments f u)
            (prepared.map fun win => mkAppN win (inputs ++ #[f,selected,u]))
          mkLambdaFVars (inputs ++ #[f,selected,u]) proof

local elab "preparedWindow%" : term => chargeOnReturnedSelection none

-- Check the native window before applying the payment rule.
set_option maxHeartbeats 24000000 in
set_option maxRecDepth 24000 in
calendar_def SignedCalendarAt.preparedWindowAtOriginalSelection
    "The measured argument window at the original selected field and report." := preparedWindow%

local elab "originalSelectionChargeType%" : term => do
  chargeOnReturnedSelection (some (← mkConstWithLevelParams ``SignedCalendarAt.preparedWindowAtOriginalSelection))

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 24000 in
calendar_theorem SignedCalendarAt.chargeReportAtOriginalSelection as SignedCalendarAt.OriginalSelectionCharge
    "The charged native result on the report of each selected original field."
    "The selected candidate's actual argument window and published writer
charge its original emitted report at the rate of the operative calendar." := originalSelectionChargeType%

end Diagonal

end BorderVNP
end Computability
end OAI
