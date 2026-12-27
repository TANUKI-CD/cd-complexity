-- Local build helper written for cd-complexity.
import Lean

/-! # A local notation for a single token

Large sections in the circuit proof use hundreds of local abbreviations.
Keep a syntax tree in the current section instead of generating and compiling
a separate macro declaration for each one. As for a normal syntax quotation,
resolve globals and section parameters when declaring the notation, and give
introduced identifiers a fresh macro scope on each use.
-/

open Lean Elab Command
namespace OAI.Porting

private partial def resolveBody : Syntax → TermElabM Syntax
  | .ident i raw n prev => do
    let globals ← resolveGlobalName n
    let vars := Term.Quotation.resolveSectionVariable (← read).sectionVars n
    let spaces ← resolveNamespaceCore (allowEmpty := true) n
    let names := (globals ++ vars).map fun (decl, fields) => Syntax.Preresolved.decl decl fields
    return .ident i raw n (names ++ spaces.map .namespace ++ prev)
  | .node i k as => return .node i k (← as.mapM resolveBody)
  | stx => return stx

private partial def expandBody (ctx : Name) (scope : MacroScope) (info : SourceInfo) : Syntax → Syntax
  | .ident _ raw n prev => .ident info raw (addMacroScope ctx n scope) prev
  | .node _ k as => .node info k (as.map (expandBody ctx scope info))
  | .atom _ v => .atom info v
  | .missing => .missing

private def expandLocal (ctx : Name) (body : Syntax) : Macro := fun ref => do
  return expandBody ctx (← getCurrMacroScope) (SourceInfo.fromRef ref) body

/-- Declare a hygienic term abbreviation that goes out of scope at `end`. -/
elab "local_atom " token:str " => " rhs:term : command => do
  let body ← liftTermElabM <| resolveBody rhs.raw
  let ctx := (← getEnv).mainModule
  let key ← liftMacroM <| MonadQuotation.addMacroScope (Name.mkSimple token.getString)
  let parser := Parser.leadingNode key Parser.maxPrec (Parser.symbol token.getString)
  for t in parser.info.collectTokens [] do
    Parser.parserExtension.add (.token t) .local
  Parser.parserExtension.add (.kind key) .local
  Parser.parserExtension.add (.parser `term key true parser 1000) .local
  macroAttribute.ext.add {
    key, declName := ``expandLocal, value := expandLocal ctx body, isBuiltin := false
  } .local

end OAI.Porting
