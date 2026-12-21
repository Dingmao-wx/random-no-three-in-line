import RandomGrid
import Lean.Util.CollectAxioms

/-! Audit every safe declaration in the project's imported modules, including
private helpers. Each transitive dependency is visited only once.
This check is separate from the proof modules and adds no axioms. -/

open Lean

run_cmd do
  let env ← getEnv
  let mut modules := 0
  let mut thms := 0
  let mut generated := 0
  let mut names : Array Name := #[]
  for m in env.header.moduleNames, data in env.header.moduleData do
    if Name.isPrefixOf `RandomGrid m then
      modules := modules + 1
      for c in data.constants do
        -- Compiler specializations are unsafe implementation stubs.
        -- They are not logical declarations. The dependency walk below
        -- still checks every axiom reachable from any safe declaration.
        if c.isUnsafe then
          generated := generated + 1
          continue
        names := names.push c.name
        match c with
        | .thmInfo _ => thms := thms + 1
        | .axiomInfo _ => throwError "Unexpected project axiom {c.name}"
        | _ => pure ()
  if thms == 0 then
    throwError "No project theorems found"
  let (_, s) := ((names.forM CollectAxioms.collect).run env).run {}
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for ax in s.axioms do
    unless allowed.contains ax do
      throwError "Unexpected axiom dependency {ax}"
  logInfo m!"Checked {modules} modules including the root, {names.size} safe declarations, {thms} theorem constants including generated proofs. Skipped {generated} unsafe compiler records as roots. Axioms {s.axioms}"
