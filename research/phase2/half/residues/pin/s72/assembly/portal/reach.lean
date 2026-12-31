import Lean.CoreM
import Lean.Util.FoldConsts

/-!
Report local declarations outside the dependency closure of the specified kit
results and exact theorem-type repeats. Run on a trusted compiled module with
its complete .olean parts. This is a review aid. A generated name or an
independent public corollary may have a good reason to stay.
-/

open Lean

private def pretty (n : Name) := privateToUserName n

private unsafe def addModule (mod : String) (decls : Std.HashMap Name ConstantInfo) :
    IO (Std.HashMap Name ConstantInfo) := do
  let file ← findOLean mod.toName
  let mut paths := #[file]
  for level in [OLeanLevel.server, OLeanLevel.private] do
    let path := level.adjustFileName file
    if ← path.pathExists then paths := paths.push path
  let parts ← readModuleDataParts paths
  let some (data, _) := parts.back? | throw (IO.userError "no module data")
  if data.isModule && paths.size != 3 then
    throw (IO.userError "need server and private .olean parts for proof dependencies")
  let mut table := decls
  for ci in data.constants do table := table.insert ci.name ci
  return table

unsafe def main (args : List String) : IO Unit := do
  let mods :: head :: rest := args | throw (IO.userError "usage")
  initSearchPath (← findSysroot)
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut home : Std.HashMap Name String := {}
  for mod in mods.splitOn "," do
    let t ← addModule mod {}
    for (n, c) in t do
      decls := decls.insert n c
      home := home.insert n mod
  let mut todo := (head::rest).map String.toName
  let mut seen : NameSet := {}
  repeat
    let n :: tail := todo | break
    todo := tail
    if seen.contains n then continue
    let some ci := decls[n]? | continue
    seen := seen.insert n
    IO.println s!"{home[n]!} {pretty n}"
    for dep in ci.getUsedConstantsAsSet do
      if decls.contains dep then todo := dep :: todo
