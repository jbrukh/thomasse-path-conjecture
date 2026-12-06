import Lean.Replay

open Lean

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
