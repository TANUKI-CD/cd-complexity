-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
-- Related modules are grouped in sections to share the cost of loading Mathlib.
import OAI.Porting.Calendar
import OAI.Computability.BorderVNP.DiagonalFundedCableRows
import OAI.Computability.BorderVNP.DiagonalPublishedFrontWindows
import OAI.Computability.BorderVNP.DiagonalCalendarSelectedHostPublication
import OAI.Computability.BorderVNP.DiagonalCalendarPacketHostEntry
import OAI.Computability.BorderVNP.DiagonalIssuedHostProgramTerm
import OAI.Computability.BorderVNP.DiagonalIssuedEnumerations
import OAI.Computability.BorderVNP.DiagonalSelectedLookupProjections

-- OAI/Computability/BorderVNP/DiagonalFundedNativePlacementCast.lean
section

/-! # Placements and writers at equal finite cable rectangles -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing

/-- Reindexing the numbered cables along their size equality preserves both
complete native placement functions. -/
theorem placements_beforeCableCast {D C ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (gap : ℕ) {cables : ℕ} (same : ne = cables) (atCable : N.Edge ↪ Fin cables)
    (retained : HEq atCable edge) :
    privatePair N cell atCable port dir old live gap = privatePair N cell edge port dir old live gap ∧
    livePair N cell atCable port dir old live gap = livePair N cell edge port dir old live gap := by
  subst cables
  cases eq_of_heq retained
  exact ⟨rfl,rfl⟩

end Packing.RoutingOutputs.NativeDemands

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM
/-- The same physical writer on two equal private/live placement functions. -/
def SlottedWriter.atEqualPlacements {w : ℕ} {ar : CubeArena.Layout} {D : Packing.Directory.Layout}
    {pp lp : ℕ → ℕ × ℕ} {pins : Pins.Layout} {pub : Arg → Word w} {mem : Memory w}
    {base : ℕ} {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {width : I → ℕ}
    (writer : SlottedWriter ar D pp lp pins pub mem base cell id width)
    (pp' lp' : ℕ → ℕ × ℕ) (same : pp=pp' ∧ lp=lp') :
    SlottedWriter ar D pp' lp' pins pub mem base cell id width := by
  rcases same with ⟨rfl,rfl⟩
  exact writer

end RoutingISA.Evaluator

namespace Diagonal
open Lean Meta RoutingISA.Evaluator ExternalSew.Fragments Packing.RoutingOutputs

private def nativeWriterType (type : Expr) : MetaM Expr := do
  let some writer ← whnfUntil type ``SlottedWriter | throwError "expected a native slotted writer"
  return writer

private def nativeArgument (app : Expr) (key : Name) : MetaM Expr := do
  let mut t := (← getConstInfo app.getAppFn.constName!).type
  for v in app.getAppArgs do
    if t.bindingName! == key then return v
    t := t.bindingBody!
  throwError "missing native argument {key}"

/-- Recover equality of the two physical placement functions from the original
observed cable count and the returned writer's literal edge-index cast. -/
def fundedPlacementFunctionEquality (observed donorType requiredType : Expr) : MetaM Expr := do
  let actual ← nativeWriterType donorType
  let wanted ← nativeWriterType requiredType
  let some src ← whnfUntil (← nativeArgument actual `pp) ``NativeDemands.privatePair | throwError "expected returned placements"
  let some dst ← whnfUntil (← nativeArgument wanted `pp) ``NativeDemands.privatePair | throwError "expected funded placements"
  let some came ← whnfUntil (← inferType observed) ``CableRows | throwError "expected the recorded cable rows"
  let some edged ← whnfUntil (← nativeArgument came `edgeID) ``Function.Embedding.trans | throwError "expected the calibrated cable renumbering"
  let some adjusted ← whnfUntil edged.getAppArgs.back! ``Equiv.toEmbedding | throwError "missing the calibrated finite equivalence"
  let some he ← whnfUntil adjusted.getAppArgs.back! ``finCongr | throwError "missing the observed cable count equality"
  let edge ← nativeArgument src `edgeID
  let some castEdge ← whnfUntil edge ``cast | throwError "expected the returned edge cast"
  let aligned := mkAppN (mkConst ``cast_heq castEdge.getAppFn.constLevels!) castEdge.getAppArgs
  return mkAppN (← mkConstWithLevelParams ``NativeDemands.placements_beforeCableCast)
    (dst.getAppArgs ++ #[← nativeArgument src `ne,he.getAppArgs.back!,edge,aligned])

/-- Move an actual returned writer to the original funded edge rectangle using
the same observed cable rows and the funded reader's SlottedWriter domain. -/
def fundedNativeWriterAt (observed donor requiredType : Expr) : MetaM Expr := do
  let input ← inferType donor
  let src ← nativeWriterType input
  let dst ← nativeWriterType requiredType
  let same ← fundedPlacementFunctionEquality observed input requiredType
  return mkAppN (mkConst ``SlottedWriter.atEqualPlacements src.getAppFn.constLevels!)
    (src.getAppArgs ++ #[donor,← nativeArgument dst `pp,← nativeArgument dst `lp,same])

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI/Computability/BorderVNP/DiagonalCalendarLookupHostKeys.lean
section

/-! # Reading the occupied private and live placements on a selected report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal
open Lean Meta Elab Term TeamContraction
private def inputPosition (fields : Array Expr) (key : Name) : MetaM Nat := do
  let some pos ← fields.findIdxM? (fun x => do return (← x.fvarId!.getUserName).eraseMacroScopes == key) |
    throwError "missing original calendar input {key}"
  return pos


private def fieldOn (application : Expr) (key : Name) : MetaM Expr := do
  let info ← getConstInfo application.getAppFn.constName!
  forallTelescope info.type fun parameters _ => do
    return application.getAppArgs[← inputPosition parameters key]!

private def allRegisteredKeys : TermElabM Expr := do
  let lookup ← mkConstWithLevelParams ``SignedCalendarAt.frozenLookupAt
  let publication ← mkConstWithLevelParams ``SignedCalendarAt.frozenSelectedHostPublication
  forallTelescope (← inferType lookup) fun original _ => do
    let prototype := mkAppN lookup original
    let some model ← whnfUntil (← inferType prototype) ``PreparationFrame.SelectedLookupSites |
      throwError "expected the original lookup"
    let some planner ← whnfUntil (← fieldOn model `task) ``SignedCalendarAt.frozenPlannerTask |
      throwError "missing the original planner occupation"
    let oper := original[← inputPosition original `oper]!
    let routing ← mkProjection oper `routing
    let values := original[← inputPosition original `values]!
    let history := original[← inputPosition original `hist]!
    let entry := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenHostProgramEntry)
      (planner.getAppArgs ++ #[routing,values,history])
    let layout := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenSites) planner.getAppArgs
    let bank ← mkProjection layout `publicWords
    let cal := mkAppN publication original
    forallBoundedTelescope (← inferType cal) (some 6) fun indices _ => do
      unless indices.size == 6 do throwError "expected all original host coordinates"
      let reached :=  mkAppN cal indices
      let site ← exprToSyntax indices[3]!
      let x ← exprToSyntax indices[4]!
      let u ← exprToSyntax indices[5]!
      let regs ← exprToSyntax (mkApp bank indices[5]!)
      let reader ← exprToSyntax entry
      withLetDecl `physicalOnOriginal (← inferType reached) reached fun physical => do
        let p ← exprToSyntax physical
        let epoch := mkIdent `epoch
        let written := mkIdent `published
        let middle := mkIdent `epochMemory
        let result ← elabTerm (← `(
          let recorded := (originalLookupSites% $site) $x $u
          issuedHostProgramOn% $reader $regs $p.2.2 (issuedField% $epoch:ident recorded)
            (issuedField% $written:ident recorded) (issuedField% $middle:ident recorded) $p.2.1)) none
        synthesizeSyntheticMVarsNoPostponing
        let result ← instantiateMVars result
        if result.hasMVar || result.hasSorry then throwError "incomplete native address proof"
        let point ← mkLetFVars #[physical] result (generalizeNondepLet := false)
        mkLambdaFVars (original ++ indices) point

local elab "completeKeys%" : term => allRegisteredKeys

set_option cleanup.letToHave false in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
calendar_theorem SignedCalendarAt.frozenSelectedHostKeys
    "At every registered selection of this actual numerical calendar, read the two occupied
placement tables, the original writer, and the machine's published memory." := completeKeys%

private def keysAtInitialSelection : TermElabM Expr := do
  let lookup ← mkConstWithLevelParams ``SignedCalendarAt.frozenLookupAt
  let keys ← mkConstWithLevelParams ``SignedCalendarAt.frozenSelectedHostKeys
  forallTelescope (← inferType lookup) fun original _ => do
    let candidate := mkAppN lookup original
    let some model ← whnfUntil (← inferType candidate) ``PreparationFrame.SelectedLookupSites |
      throwError "missing the acquired initial lookup"
    let actual := mkAppN keys (original ++ #[← fieldOn model `wire,← fieldOn model `same,← fieldOn model `F,candidate])
    mkLambdaFVars original actual
local elab "bareKeys%" : term => keysAtInitialSelection

set_option cleanup.letToHave false in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
calendar_theorem SignedCalendarAt.frozenLookupHostKeys
    "Read these same tables directly on the frame acquired by the bare lookup." := bareKeys%


end Diagonal

end BorderVNP
end Computability
end OAI

end
