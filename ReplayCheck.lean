import Lean.CoreM
import Lean.Replay

/-! Optional check of the compiled project. Run after building the library with
`lake env lean --run ReplayCheck.lean`. The starting environment contains only
Mathlib and its imports. The kernel checks the local declarations a second time.
This file is a standalone driver and is never imported by the proof. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let project ← Lean.importModules #[{module := `TwoPoint}] {}
  let mut fresh : Std.HashMap Name ConstantInfo := {}
  let mut modules := 0
  let mut entries := 0
  for mod in project.header.moduleNames, data in project.header.moduleData do
    if (`TwoPoint).isPrefixOf mod then
      modules := modules + 1
      for ci in data.constants do
        entries := entries + 1
        if ci.isUnsafe || ci.isPartial || ci.isAxiom then
          throw <| IO.userError s!"Unsupported local declaration {ci.name}"
        if let some earlier := fresh[ci.name]? then
          if earlier.type != ci.type || earlier.value? true != ci.value? true then
            throw <| IO.userError s!"Inconsistent repeated declaration {ci.name}"
          IO.println s!"Identical generated declaration {ci.name} also in {mod}"
        fresh := fresh.insert ci.name ci
  if fresh.isEmpty then throw <| IO.userError "No TwoPoint declarations loaded"
  IO.println s!"Read {entries} entries from {modules} modules."
  IO.println s!"Replaying {fresh.size} distinct names in the Mathlib environment."
  let base ← Lean.importModules #[{module := `Mathlib}] {}
  for (name, _) in fresh do
    if base.contains name then throw <| IO.userError s!"Name collision {name}"
  let checked ← base.toKernelEnv.replay fresh
  for (name, _) in fresh do
    if (checked.find? name).isNone then throw <| IO.userError s!"Missing {name}"
  IO.println "Kernel replay PASS"
