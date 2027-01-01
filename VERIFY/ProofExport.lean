module
import LeanExport.Basic

/-!
A memory-mapping-conscious front end for Lean 4.37.1's LeanExport.dumpEnv.
Load all three .olean parts for every project import, including private
proof bodies. Omit executable IR for local modules when exporting proofs.
All other dependencies use the standard resolver. The input module and
list of requested constants must be supplied explicitly.
-/
open Lean

private def projectArtifacts : IO (NameMap ImportArtifacts) := do
  let dir : System.FilePath := ".lake/build/lib/lean"
  let mut arts : NameMap ImportArtifacts := {}
  for path in ← dir.walkDir do
    if path.extension != some "olean" then continue
    let mod := ((path.withExtension "").components.drop dir.components.length).foldl Name.str Name.anonymous
    let parts := #[path, OLeanLevel.server.adjustFileName path, OLeanLevel.private.adjustFileName path]
    arts := arts.insert mod (.ofArrays #[parts, #[]])
  return arts

public def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mod :: "--" :: decls := args | throw <| IO.userError "Expected MODULE -- DECLARATIONS"
  if decls.isEmpty then throw <| IO.userError "Expected declarations"
  let arts ← projectArtifacts
  let root := mod.toName
  unless arts.contains root do throw <| IO.userError s!"No compiled target {root}"
  let env ← importModules #[{module := root}] {} (arts := arts) (level := .private)
  LeanExport.dumpEnv env (some (decls.map String.toName))
