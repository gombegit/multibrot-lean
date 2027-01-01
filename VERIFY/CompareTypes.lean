module

import Lean.Environment

/-!
After building Challenge and Solution from the current sources, run
`lake env lean --run VERIFY/CompareTypes.lean` from the project root.

Read the two modules separately because their declarations share names.
The kernel checks the types in the environment of Challenge's imports alone.
This assumes trusted, up-to-date build artifacts. It neither verifies proof
bodies nor replaces the axiom audits, replay or sandboxed Comparator.
-/

open Lean

private def targets : List Name :=
  [`MultibrotDensity.density_of_hyperbolicity_general_exponent, `MultibrotDensity.density_of_hyperbolicity]

private def readTypes (mod : Name) : IO (Array Import × List Expr) := do
  let path : System.FilePath := s!".lake/build/lib/lean/{mod}.olean"
  let #[(api, _), _, (full, _)] ← readModuleDataParts #[
      path, OLeanLevel.server.adjustFileName path, OLeanLevel.private.adjustFileName path] |
    throw <| IO.userError s!"Incomplete compiled module {mod}"
  let types ← targets.mapM fun name => do
    let some sig := api.constants.find? (·.name == name) |
      throw <| IO.userError s!"{mod} does not export {name}"
    let some (.thmInfo thm) := full.constants.find? (·.name == name) |
      throw <| IO.userError s!"{mod} does not declare theorem {name}"
    unless thm.levelParams.isEmpty && sig.levelParams.isEmpty && sig.type == thm.type do
      throw <| IO.userError s!"Unexpected universe parameters or inconsistent signature for {mod}.{name}"
    return sig.type
  return (api.imports, types)

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let (imports, expected) ← readTypes `Challenge
  let (_, actual) ← readTypes `Solution
  let env ← importModules imports {} (level := .exported)
  for name in targets, lhs in expected, rhs in actual do
    for (mod, type) in [(`Challenge, lhs), (`Solution, rhs)] do
      let .ok sort := Kernel.check env {} type |
        throw <| IO.userError s!"Kernel could not check the type of {name} from {mod}"
      unless sort == mkSort .zero do
        throw <| IO.userError s!"Expected a proposition for {name} in {mod}"
    let .ok true := Kernel.isDefEq env {} lhs rhs |
      throw <| IO.userError s!"Kernel type comparison failed for {name}"
    IO.println s!"{name} has definitionally equal types in Challenge and Solution"
  IO.println "PASS (types only) Both compiled theorem statements agree."
