import Lean.Replay
import Lean.Util.FoldConsts
/-!
# Recheck the proof dependencies in a fresh kernel

After building the library, run
`lake env lean -s 65536 --run scripts/Replay.lean`.
An optional list of fully qualified names replaces the default targets.
The replay visits the transitive dependencies of both the types and
the proof terms, including their imported dependencies.
-/

open Lean

def proofTargets : List Name := [
  `CDComplexity.cube_arithmetic_pos, `CDComplexity.cube_arithmetic_all_pos,
  `CDComplexity.cube_map_arithmetic_pos, `CDComplexity.omega_arithmetic_pos,
  `CDComplexity.Triangular.walsh_cut,
  `CDComplexity.walshArith_halves, `CDComplexity.Endpoint.walshArith_iff_program,
  `CDComplexity.arithmetic_vs_walsh,
  `Sharp.hsquare_root,
  `CDComplexity.walsh_rational, `CDComplexity.theoremB_rational,
  `CDComplexity.theoremB_height, `CDComplexity.arithmetic_large_characteristic,
  `CDComplexity.cd_arith_iff_prime, `CDComplexity.loop_arith_iff_prime,
  `CDComplexity.cd_arith_iff_pointwise, `CDComplexity.loop_arith_iff_pointwise,
  `CDComplexity.arithmetic_theta_rational, `CDComplexity.programs_theta,
  `CDComplexity.cd_isTheta,
  `CDComplexity.loop_isTheta, `CDComplexity.cd_sharp_iff_walsh,
  `CDComplexity.products_theta, `CDComplexity.parameter_theta, `CDComplexity.real_parameter_theta,
  `CDComplexity.products_iff_pointwise, `CDComplexity.parameter_iff_pointwise,
  `CDComplexity.loop_sharp_iff_walsh, `CDComplexity.sharp_iff_dyadic]

def extract (env : Environment) (args : List Name) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut todo := args
  let mut result := ({} : Std.HashMap Name ConstantInfo)
  while let n :: ns := todo do
    todo := ns
    if result.contains n then continue
    let some ci := env.find? n | throw <| IO.userError s!"unknown declaration {n}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"unsafe or partial constant {n}"
    result := result.insert n ci
    match ci with
    | .inductInfo i => todo := i.all ++ todo
    | .axiomInfo _ =>
      IO.println s!"Axiom {n}"
      unless [`propext,`Classical.choice,`Quot.sound].contains n do
        throw <| IO.userError s!"unexpected axiom {n}"
    | _ => pure ()
    for d in ci.getUsedConstantsAsSet do
      unless result.contains d do todo := d :: todo
  return result

/-- Keep whole imported modules together and report progress during long replays. -/
def replayModules (env : Environment) (initial : Kernel.Environment)
    (all : Std.HashMap Name ConstantInfo) : IO Kernel.Environment := do
  let mut fresh := initial
  let mut todo := all
  let mut group : Std.HashMap Name ConstantInfo := {}
  for name in env.header.moduleNames, data in env.header.moduleData do
    for decl in data.constants do
      let some info := todo[decl.name]? | continue
      group := group.insert decl.name info
      todo := todo.erase decl.name
    -- The calendar construction has especially large proof terms.
    let batch := if (`OAI.Computability.BorderVNP).isPrefixOf name then 100 else 1000
    if group.size >= batch || todo.isEmpty then
      IO.println s!"Checking through {name}, {all.size - todo.size}/{all.size}"
      (← IO.getStdout).flush
      fresh ← fresh.replay group
      group := {}
    if todo.isEmpty then break
  unless todo.isEmpty && group.isEmpty do
    throw <| IO.userError "incomplete declaration list"
  return fresh

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let targets := if args.isEmpty then proofTargets else args.map String.toName
  let env ← importModules #[{module := `CDComplexity}] {}
  let all ← extract env targets
  IO.println s!"Replaying {all.size} declarations with the Lean kernel"
  (← IO.getStdout).flush
  -- The kernel introduces all four quotient constants in one operation.
  -- Initialize them once and compare them with the imported primitives.
  let base ← extract env [`Quot, `Eq]
  let prim ← (← mkEmptyEnvironment).toKernelEnv.replay base
  let targetsQ := [`Quot, `Quot.mk, `Quot.lift, `Quot.ind]
  for n in targetsQ do
    unless prim.find? n == env.find? n do
      throw <| IO.userError s!"quotient primitive mismatch {n}"
  let rest := targetsQ.foldl (fun m n => m.erase n) all
  let fresh ← replayModules env prim (base.fold (fun m n _ => m.erase n) rest)
  for (n, _) in all do
    unless (fresh.find? n).isSome do throw <| IO.userError s!"missing declaration {n}"
  for n in targets do
    unless fresh.find? n == env.find? n do throw <| IO.userError s!"theorem mismatch {n}"
    IO.println s!"Kernel checked {n}"
