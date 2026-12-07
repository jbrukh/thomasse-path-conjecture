import Lean.Replay
import Lean.Util.FoldConsts

open Lean

/-- Follow dependencies through theorem bodies, including private helpers. -/
private def proofDependencies (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut pending := [root]
  repeat
    let name :: rest := pending | break
    pending := rest
    unless seen.contains name do
      seen := seen.insert name
      if let some decl := env.find? name then
        pending := decl.getUsedConstantsAsSet.toList ++ pending
  return seen

/-- Recheck the project modules for the theorem, sharpness and the separate
graph-statement check. Replay each module against its own imports so
that private declarations have the same scope as in its original build. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let project ← importModules #[{ module := `Thomasse.AllDegrees.Sharpness },
                               { module := `Thomasse.AllDegrees.GraphStatement }] {}
  for name in [`Thomasse.AllDegrees.finitePath, `Thomasse.AllDegrees.sharpness,
               `Thomasse.AllDegrees.GraphStatement.statement, `Thomasse.AllDegrees.GraphStatement.concrete] do
    unless project.contains name do throw (IO.userError s!"Missing declaration {name}")
  let dependencies := proofDependencies project `Thomasse.AllDegrees.thomasseExact
  for name in [`Thomasse.AllDegrees.EndFamily.countEnds, `Thomasse.AllDegrees.positionIdentity,
               `Thomasse.AllDegrees.ReservedSupport.referenceBounds, `Thomasse.AllDegrees.singleWitnessBounds,
               `Thomasse.AllDegrees.Pinned.witnessCounts, `Thomasse.AllDegrees.countCycleIntervals,
               `Thomasse.AllDegrees.greedyIntervalBound] do
    unless dependencies.contains name do
      throw (IO.userError s!"The exact-length proof does not use {name}")
  let mut checked := 0
  let mut modules := 0
  for name in project.header.moduleNames, data in project.header.moduleData do
    if (`Thomasse).isPrefixOf name then
      let base ← importModules data.imports {}
      let declarations := Std.HashMap.ofList (data.constNames.zip data.constants).toList
      let _ ← Environment.replay declarations (base.setMainModule name)
      checked := checked + declarations.size
      modules := modules + 1
  IO.println s!"Kernel replay accepted {checked} declarations in {modules} project modules."
