-- Local build helper written for cd-complexity.
import Lean

/-! # Checking large calendar declarations

Some of the original specializations elaborate a proof, infer its
proposition and package both as a dependent pair. Here the inferred
type and its inhabitant are submitted to the kernel separately. This
also works for a noncomputable function with a large inferred type.
-/

open Lean Meta Elab Command Term

namespace OAI.Porting

private def checkCalendarTerm (n : Ident) (doc : StrLit) (val : Term) (isProof : Bool)
    (statement : Option (Ident × StrLit) := none) : CommandElabM Unit := runTermElabM fun sectionArgs => do
  let (ty, value) ← withFreshCache do
    let expr ← elabTerm val none
    synthesizeSyntheticMVarsNoPostponing
    let expr := ShareCommon.shareCommon' (← instantiateMVars expr)
    let vars ← (Lean.collectFVars {} expr).addDependencies
    let params := sectionArgs.filter (fun x => vars.fvarSet.contains x.fvarId!)
    let ty ← levelMVarToParam (← instantiateMVars (← mkForallFVars params (← inferType expr)))
    let body ← instantiateMVars (← mkLambdaFVars params expr)
    if body.hasMVar || ty.hasMVar || body.hasFVar || ty.hasFVar then
      throwErrorAt val "the calendar declaration has unbound inputs"
    if body.hasSorry || ty.hasSorry then
      throwErrorAt val "incomplete calendar declaration"
    pure (ShareCommon.shareCommon' (ty, body))
  let name := (← getCurrNamespace) ++ n.getId
  let levelParams := (Lean.collectLevelParams {} ty).params.toList
  let ns ← getCurrNamespace
  let signature := match statement with
    | some (id, _) => ns ++ id.getId
    | none => name.appendAfter "Type"
  addDecl (.defnDecl {
    name := signature, levelParams, type := ← inferType ty, value := ty
    hints := .abbrev, safety := .safe })
  modifyEnv fun env => addNoncomputable env signature
  if let some (_, text) := statement then addDocStringCore signature text.getString
  let type ← mkConstWithLevelParams signature
  if isProof then
    addDecl (.thmDecl { name, levelParams, type, value })
  else
    addDecl (.defnDecl { name, levelParams, type, value, hints := .regular 0, safety := .safe })
    modifyEnv fun env => addNoncomputable env name
  addDocStringCore name doc.getString

/-- Infer the type of a noncomputable calendar operation. -/
elab "calendar_def " n:ident doc:str " := " val:term : command =>
  checkCalendarTerm n doc val false

/-- Infer the statement of a proof at the supplied calendar arguments. -/
elab "calendar_theorem " n:ident doc:str " := " val:term : command =>
  checkCalendarTerm n doc val true

/-- Preserve a named statement when later proofs read its parameters. -/
elab "calendar_theorem " n:ident " as " st:ident descr:str doc:str " := " val:term : command =>
  checkCalendarTerm n doc val true (some (st, descr))

end OAI.Porting
