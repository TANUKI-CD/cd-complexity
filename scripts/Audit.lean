import CDComplexity
import Lean.Util.CollectAxioms

/-!
# Audit the theorems imported by CDComplexity

Run `lake env lean scripts/Audit.lean` after building CDComplexity.
The main entry point always checks the named results. This additional
check includes private theorems, generated lemmas and the imported
modules from the two earlier papers, Open TANUKI, OpenAI and Alman.
-/

open Lean

set_option maxHeartbeats 60000000 in
run_cmd do
  let env ← getEnv
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  for source in [`CDComplexity, `proofs, `specs, `OpenTanuki, `OAI, `Alman] do
    let mut modules : Nat := 0
    let mut proofs : Nat := 0
    for name in env.header.moduleNames, data in env.header.moduleData do
      unless source.isPrefixOf name do continue
      modules := modules + 1
      for decl in data.constants do
        match decl with
        | .thmInfo _ | .axiomInfo _ =>
          proofs := proofs + 1
          for ax in ← collectAxioms decl.name do
            unless standard.contains ax do
              throwError "{name} declaration {decl.name} depends on {ax}"
        | _ => pure ()
    if modules == 0 then throwError "no modules from {source} were imported"
    logInfo m!"{source} checked {proofs} theorem declarations in {modules} modules"
