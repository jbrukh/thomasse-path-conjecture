import Lean.Replay
import Lean.Util.FoldConsts

open Lean

/-- Traverse project definitions and proof terms from the public graph
statement. This check fails if a future refactor bypasses the new proof. -/
private partial def visit (env : Environment) (n : Name) (seen : NameSet) : NameSet := Id.run do
  if seen.contains n then return seen
  let some decl := env.find? n | return seen
  let mut used := seen.insert n
  for c in decl.getUsedConstantsAsSet do
    if (`Thomasse).isPrefixOf c || (`_private.Thomasse).isPrefixOf c then
      used := visit env c used
  return used

private def checkRoute (env : Environment) : IO Unit := do
  let used := visit env `Thomasse.AllDegrees.GraphStatement.statement {}
  let required := #[`Thomasse.AllDegrees.thomasse, `Thomasse.AllDegrees.largePacking,
                    `Thomasse.AllDegrees.ReservedSupport.cycleCap,
                    `Thomasse.AllDegrees.fixedStartBound, `Thomasse.AllDegrees.ReturnData.existsOutside,
                    `Thomasse.AllDegrees.ReturnData.firstEntry, `Thomasse.AllDegrees.ReturnData.nonemptyU,
                    `Thomasse.AllDegrees.reserveCycles, `Thomasse.AllDegrees.degreeBound,
                    `Thomasse.AllDegrees.onePathBound, `Thomasse.AllDegrees.buildReturn,
                    `Thomasse.AllDegrees.ReturnData.entrySize, `Thomasse.AllDegrees.ReturnData.exitSize,
                    `Thomasse.AllDegrees.ReturnData.commonHeads,
                    `Thomasse.AllDegrees.ReturnData.predecessorDegree,
                    `Thomasse.AllDegrees.ReturnData.entriesMissExits,
                    `Thomasse.AllDegrees.Pinned.twoPathBound,
                    `Thomasse.AllDegrees.ReturnData.intervalRestrictions,
                    `Thomasse.AllDegrees.ReturnData.lastEligible, `Thomasse.AllDegrees.marking,
                    `Thomasse.AllDegrees.ReturnData.markingContradiction]
  for n in required do
    unless used.contains n do throw (IO.userError s!"Proof dependency missing: {n}")
  IO.println s!"Checked {required.size} dependencies of the shortened graph theorem."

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
  checkRoute project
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
