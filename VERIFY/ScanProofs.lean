module

import Lean.Environment
import Lean.Util.FoldConsts

/-!
Read the full declarations, including private bodies, of project modules.
Catch direct references to a proof placeholder even when a source scan
found no such token. The selected Mathlib and toolchain imports are checked
separately by the transitive axiom audit of the target theorems.
-/
open Lean

private def inspectModule (path : System.FilePath) (expected : List String) : IO (Nat × Nat) := do
  let #[_, _, (body, _)] ← readModuleDataParts #[
      path, OLeanLevel.server.adjustFileName path, OLeanLevel.private.adjustFileName path] |
    throw <| IO.userError s!"Incomplete compiled module {path}"
  let mut bad := 0
  -- Compare simple source names within their module, including private declarations.
  let mut seen : Std.HashSet String := {}
  for c in body.constants do
    if let .str _ part := c.name then seen := seen.insert part
    if let .axiomInfo _ := c then
      IO.println s!"Local axiom in {path} at {c.name}"
      bad := bad + 1
    let uses := c.getUsedConstantsAsSet
    for forbidden in [Name.mkSimple "sorryAx", `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler] do
      if uses.contains forbidden then
        IO.println s!"Disallowed reference in {path} at {c.name} to {forbidden}"
        bad := bad + 1
  for decl in expected do
    unless seen.contains decl do
      IO.println s!"Missing compiled name in {path}: {decl}"
      bad := bad + 1
  return (body.constants.size, bad)

public def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let stdin ← IO.getStdin
  let mut count := 0
  let mut decls := 0
  let mut names := 0
  let mut bad := 0
  repeat
    let name ← stdin.getLine
    if name.isEmpty then break
    let file :: expected := name.trimAscii.toString.splitOn "\t" |
      throw <| IO.userError "Missing file path"
    let (n, errors) ← inspectModule file expected
    names := names + expected.length
    count := count + 1
    decls := decls + n
    bad := bad + errors
  IO.println s!"Checked {names} ordinary source names against compiled bodies."
  IO.println s!"Scanned {count} compiled project modules and {decls} declarations. Findings {bad}."
  if count == 0 || bad != 0 then return 1
  return 0
