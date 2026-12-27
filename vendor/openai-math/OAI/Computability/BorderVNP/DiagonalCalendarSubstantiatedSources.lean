-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
import OAI.Computability.BorderVNP.DiagonalCalendarSourceRunsAtCandidates
import OAI.Computability.BorderVNP.DiagonalCalendarOriginalSourceCompletion

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal
open Lean Meta TeamContraction.ProcessorSlots
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000
set_option Elab.async false

/-- Keep the binder and let types of the measured source runner. Its last
application supplies the calendar, the chosen continuation, the base,
the owner table and the issued data. The completion uses the very same
inputs with the preparation projected from that continuation. -/
private partial def protectInputs (e : Expr) : MetaM Expr := do
  match e with
  | .lam n t b bi => return .lam n t (← protectInputs b) bi
  | .letE n t v b nd => return .letE n t v (← protectInputs b) nd
  | .mdata m b => return .mdata m (← protectInputs b)
  | _ =>
    unless e.isAppOfArity ``SignedCalendarAt.frozenOriginalRunsAtPreparedNext 57 do
      throwError "expected the original prepared runner on four selected inputs"
    let args := e.getAppArgs
    let before := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenPreparationOnNativeNext)
      (args.extract 0 54)
    let prep := mkProj ``Subtype 0 before
    return mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.chosenOriginalSourceComplete)
      (args.extract 0 51 ++ #[args[53]!, prep] ++ args.extract 54 57)

private def protectedMeasuredCall : MetaM Expr := do
  let .defnInfo runner ← getConstInfo ``SignedCalendarAt.frozenOriginalRunsOfCandidates
    | throwError "expected the original calendar input runner"
  protectInputs runner.value

-- Submit the operation and its type together, sharing the repeated calendar arguments.
set_option maxHeartbeats 26000000 in
set_option maxRecDepth 24000 in
open Lean.Elab.Command in
run_cmd liftTermElabM do
  let prior ← getConstInfo ``SignedCalendarAt.frozenOriginalRunsAtPreparedNext
  let body := ShareCommon.shareCommon' (← protectedMeasuredCall)
  let (ty, body) := ShareCommon.shareCommon' (← inferType body, body)
  let name := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenSubstantiatedAtSources
  addDecl (.thmDecl { name, levelParams := prior.levelParams, type := ty, value := body })
  addDocStringCore name "The measured native call substantiates each guarded original source on its true prefix."

end Diagonal

end BorderVNP
end Computability
end OAI
