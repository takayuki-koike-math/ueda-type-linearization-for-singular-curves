import UedaSupplement
import Lean

/-! Check that the shared proof modules come from the one pinned ANNS package.
Run from the repository root with `lake env lean Verification/Origins.lean`.
-/

open Lean Elab Command System

namespace UedaOriginAudit

private def sharedRoots : List Name := [`ANNS, `Oka, `UedaTypeLinearization]

private def within (root path : FilePath) : Bool :=
  root.components.isPrefixOf path.components

/-- Distinct real package roots visible to Lean, including shadowed candidates. -/
private def candidates (paths : Lean.SearchPath) (pkg : Name) (ext : String) :
    IO (Array FilePath) := do
  let mut found := #[]
  for base in paths do
    let dir := base / pkg.toString
    let file := dir.addExtension ext
    let candidate ← if ← dir.isDir then pure (some dir)
      else if ← file.pathExists then pure (some file) else pure none
    if let some candidate := candidate then
      let real ← realPathNormalized candidate
      if !found.contains real then found := found.push real
  return found

private def checkUnique (paths : Lean.SearchPath) (pkg : Name) (ext : String) :
    CommandElabM Unit := do
  let roots ← liftIO <| candidates paths pkg ext
  unless roots.size == 1 do
    throwError "expected one {ext} origin for {pkg}, found {roots.size}: {roots}"

def check : CommandElabM Unit := do
  let env ← getEnv
  let modules := env.header.moduleNames.filter (fun m => sharedRoots.contains m.getRoot)
  unless modules.size == 820 do
    throwError "expected 820 shared modules from the pinned ANNS revision, found {modules.size}"
  let repo ← liftIO IO.currentDir
  let sourceRoot ← liftIO <| realPathNormalized (repo / ".lake" / "packages" / "anns")
  let buildRoot ← liftIO <| realPathNormalized
    (sourceRoot / ".lake" / "build" / "lib" / "lean")
  let oleanPaths ← liftIO searchPathRef.get
  let sourcePaths ← liftIO getSrcSearchPath
  for pkg in sharedRoots do
    checkUnique oleanPaths pkg "olean"
    checkUnique sourcePaths pkg "lean"
  for m in modules do
    let olean ← liftIO <| findOLean m >>= realPathNormalized
    unless within buildRoot olean do
      throwError "shared module {m} resolves outside ANNS build directory: {olean}"
    let source ← liftIO <| findLean sourcePaths m >>= realPathNormalized
    unless within sourceRoot source do
      throwError "shared module {m} resolves outside ANNS source directory: {source}"
  logInfo m!"PASS origins | {modules.size} modules"

end UedaOriginAudit

run_cmd UedaOriginAudit.check
