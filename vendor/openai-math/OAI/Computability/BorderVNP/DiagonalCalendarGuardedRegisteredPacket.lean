-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
import OAI.Computability.BorderVNP.DiagonalCalendarSubstantiatedRegistrations
import OAI.Computability.BorderVNP.DiagonalRoutedReportCutSupport
import OAI.Computability.BorderVNP.DiagonalCalendarCandidateReader
import OAI.Computability.BorderVNP.DiagonalSignedCalibratedWriters

/-! # Signed native packets from the registered original source

The cell and row data in a registered completion determine the arguments of the
guarded packet rule. The original charged reader and the completion use the
same native continuation. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal
open Lean Meta Elab Term
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

open Lean Meta Elab Term in
private partial def receiptHead (e : Expr) : Expr :=
  match e.consumeMData with
  | .letE _ _ value body _ => receiptHead (body.instantiate1 value)
  | term =>
    let reduced := term.headBeta
    if reduced == term then term else receiptHead reduced

open Lean Meta Elab Term in
private def candidateParameters (count : Nat) (type : Expr) : MetaM (Array Name) := do
  let mut rest := type
  let mut names := #[]
  for _ in [:count] do
    let .forallE name _ body _ := receiptHead rest | throwError "unexpected prepared row parameters"
    names := names.push name
    rest := body
  return names


private def originalInputs (witness : Expr) : MetaM (Array Expr) := do
  let completion := receiptHead witness.getAppArgs[0]!
  unless completion.isAppOf ``BorderVNP.RoutingISA.Evaluator.UncheckedCandidate.Completion do
    throwError "expected a native row completion"
  let receipt := completion.getAppArgs
  let recorded := receiptHead receipt[receipt.size-2]!
  let some candidate ← withTransparency .all <|
      whnfUntil recorded ``BorderVNP.RoutingISA.Evaluator.PreparedCellRows.candidate
    | throwError "unexpected original candidate {recorded.getAppFn.constName?}"
  let args := candidate.getAppArgs
  let names ← candidateParameters args.size (← getConstInfo ``BorderVNP.RoutingISA.Evaluator.PreparedCellRows.candidate).type
  let argument := fun (key : Name) => do
    let some index := names.idxOf? key | throwError "actual candidate has no {key} field"
    pure args[index]!
  let .lam _ _ body _ := receiptHead witness.getAppArgs[1]! | throwError "missing protected source items"
  let rowsAndProtection := receiptHead body
  unless rowsAndProtection.isAppOfArity ``And 2 do throwError "missing original row matrix"
  let rowEq := receiptHead rowsAndProtection.getAppArgs[0]!
  unless rowEq.isAppOfArity ``Eq 3 do throwError "missing recovered counts"
  let counts := rowEq.getAppArgs.back!
  unless !counts.hasLooseBVar 0 do throwError "recovered counts depend on the completion"
  let protectedAndTotal := receiptHead rowsAndProtection.getAppArgs[1]!
  unless protectedAndTotal.isAppOfArity ``And 2 do throwError "missing protection and true totals"
  let .forallE coord domain coordinate info := receiptHead protectedAndTotal.getAppArgs.back!
    | throwError "missing column coordinate"
  let totalEq := receiptHead coordinate
  unless totalEq.isAppOfArity ``Eq 3 do throwError "missing signed term total"
  let column := Expr.lam coord domain totalEq.getAppArgs.back! info
  unless !column.hasLooseBVar 0 do throwError "true column depends on the completion"
  return #[← argument `J, ← argument `banks, ← argument `i, ← argument `q, ← argument `v,
    args.back!, receipt.back!, counts.lowerLooseBVars 1 1, column.lowerLooseBVars 1 1]

/-- Select the bank presentation before specializing the join. Both domains
use the same restored prefix. During the conversion the join is a variable,
so checking the private input spaces does not evaluate the entire program
that constructs the joined cells. -/
private def atRestoredBank (operation bank : Expr) : MetaM (Expr × Expr) := do
  let .forallE j jt _ ji ← whnf (← inferType operation)
    | throwError "expected a join after selecting the private family"
  let bankType ← inferType bank
  let (ascribed, canonicalJoin) ← withLocalDecl j ji jt fun joined => do
    let .forallE b _ result bi ← whnf (← inferType (mkApp operation joined))
      | throwError "expected a bank after selecting the join"
    let (bankDomain, originalJoin) ← forallBoundedTelescope bankType (some 1) fun fields target => do
      let some equiv ← whnfUntil target ``Equiv | throwError "expected a private bank equivalence"
      let source := equiv.getAppArgs[0]!
      unless source.isAppOf ``RoutingISA.Evaluator.JoinedCells.Private do
        throwError "the bank has no joined private input"
      let restored := source.appArg!
      unless restored.isAppOfArity ``RoutingISA.Evaluator.PreparedOwned.join 24 do
        throwError "expected a join applied to the restored exterior and prefix"
      let sel := mkApp2 joined restored.appFn!.appArg! restored.appArg!
      let domain := mkApp source.appFn! sel
      let bankDomain ← mkForallFVars fields (mkApp2 equiv.getAppFn domain equiv.appArg!)
      return (bankDomain, restored.appFn!.appFn!)
    let ty ← mkForallFVars #[joined] (.forallE b bankDomain result bi)
    return (ty, originalJoin)
  return (mkApp2 (mkConst ``id [.zero]) ascribed operation, canonicalJoin)

/-- Scope the packet predicate over the unspecialized join as well.
The kernel can check the arguments of the row constructor in that
smaller context, then substitute the actual restored bank. -/
private def selectedPacketClaim (operation : Expr) (data : Array Expr) : MetaM Expr := do
  forallBoundedTelescope (← inferType operation) (some 11) (whnfType:=true) fun xs result => do
    unless xs.size == 11 && data.size == 9 do
      throwError "expected the nine packet inputs and two proofs"
    -- Abstract once over the shared expression graph.
    if (result.abstract (xs.extract 9 11)).hasLooseBVars then
      throwError "packet statement depends on its evidence"
    return mkAppN (← mkLambdaFVars (xs.extract 0 9) result) data

/-- Build the actual original guarded packet from the real registered operation of this native continuation. -/
private def registeredPacket : MetaM (Expr × Expr) := do
  let hName := ``SignedCalendarAt.frozenSubstantiatedAtRegisteredSources
  let info ← getConstInfo hName
  forallBoundedTelescope info.type (some 60) (whnfType:=true) fun inputs remaining => do
    unless inputs.size == 60 do throwError "expected the registered 60-field original receipt"
    let registration := (← inferType inputs[59]!).consumeMData
    let rule ← match registration with
      | .proj _ 1 concrete => pure concrete
      | other =>
        unless other.getAppFn.constName?.any (·.toString.endsWith ".OriginalReportRule.runs") do
          throwError "the actual receipt has no registration"
        pure other.getAppArgs.back!
    unless rule.isAppOfArity ``SignedCalendarAt.frozenRegistrationAtNativeNext 57 do
      throwError "the source has lost the registered native continuation"
    let source := rule.getAppArgs
    for i in [:3] do
      unless ← isDefEq source[54+i]! inputs[55+i]! do throwError "mismatched registered original coordinate"
    let original := mkAppN (← mkConstWithLevelParams hName) inputs
    let some witness ← whnfUntil remaining ``Exists | throwError "missing registered completion"
    let actual ← originalInputs witness
    unless actual.size==9 do throwError "missing original guarded data"
    for i in [:3] do
      unless ← isDefEq actual[2+i]! inputs[55+i]! do throwError "mismatched original candidate coordinates"
    let some pair ← whnfUntil (← inferType inputs[57]!) ``Prod | throwError "the original private assignment is not a pair"
    let privateFamily ← mkLambdaFVars #[inputs[56]!] pair.getAppArgs[1]!
    let feasibility := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenDeployedFeasiblePost) (source.extract 0 49)
    forallBoundedTelescope (← inferType feasibility) (some 1) (whnfType:=true) fun rates _ => do
      let feasible := mkAppN feasibility rates
      let gStart := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenGuardedPacketsAtCandidateNext) (source.extract 0 50)
      let (sizes, _, remainingG) ← forallMetaBoundedTelescope (← inferType gStart) 13
      let .forallE _ expected _ _ ← whnf remainingG | throwError "missing deployed post feasibility"
      unless ← isDefEq expected (← inferType feasible) do throwError "original post and guarded dimensions disagree"
      let shape ← sizes.mapM instantiateMVars
      unless shape.size==13 && shape.all (!·.hasMVar) do throwError "unresolved native guarded geometry"
      let operation := mkAppN gStart ((shape.push feasible) ++ source.extract 50 54 ++ #[privateFamily])
      let (g, restored) ← atRestoredBank operation actual[1]!
      unless ← isDefEq restored actual[0]! do throwError "the bank uses a different joined prefix"
      let actual := actual.set! 0 restored
      let k := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenKeptOfCandidatePost) (source.extract 0 54)
      forallBoundedTelescope (← inferType k) (some 8) (whnfType:=true) fun costs _ => do
        unless costs.size==8 do throwError "expected the selected seven charge coordinates and post receipt"
        let kept := mkAppN k costs
        let combined := mkAppN g (actual ++ #[original,kept])
        let result ← selectedPacketClaim g actual
        let some conclusion ← whnfUntil result ``Exists | throwError "the recorded packet is incomplete"
        unless conclusion.getAppArgs[0]!.getAppFn.constName? ==
            witness.getAppArgs[0]!.getAppFn.constName? do throwError "the native completion head changed"
        let args := inputs ++ rates ++ costs
        let claim ← mkForallFVars args result
        let proof ← mkLambdaFVars args combined
        return (claim, proof)

-- Submit the operation and its type together, sharing the repeated calendar arguments.
set_option maxHeartbeats 26000000 in
set_option maxRecDepth 24000 in
open Lean.Elab.Command in
run_cmd liftTermElabM do
  let prior ← getConstInfo ``SignedCalendarAt.frozenSubstantiatedAtRegisteredSources
  let (ty, body) ← withFreshCache registeredPacket
  let (ty, body) := ShareCommon.shareCommon' (ty, body)
  let name := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.guardedRegisteredPacket
  addDecl (.thmDecl { name, levelParams := prior.levelParams, type := ty, value := body })
  addDocStringCore name "The protected registered runs yield a completed packet with the original signed
column on the same raw pin, history, private assignment and native continuation."

end Diagonal

end BorderVNP
end Computability
end OAI
