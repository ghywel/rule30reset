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
  let mods :: head :: rest := args
    | throw (IO.userError "usage: lean --run tools/KitScope.lean MODULE[,MODULE] FULL_NAME ...")
  initSearchPath (← findSysroot)
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for mod in mods.splitOn "," do decls ← addModule mod decls
  let mut todo := (head::rest).map String.toName
  for root in todo do
    unless decls.contains root do throw (IO.userError s!"missing local declaration {root}")
  let mut seen : NameSet := {}
  repeat
    let n :: tail := todo | break
    todo := tail
    if seen.contains n then continue
    let some ci := decls[n]? | continue
    seen := seen.insert n
    for dep in ci.getUsedConstantsAsSet do
      if decls.contains dep then todo := dep :: todo
  let mut types : Std.HashMap Expr Name := {}
  let mut outside := 0
  for (_, ci) in decls do
    let n := pretty ci.name
    unless seen.contains ci.name do
      outside := outside + 1
      if !n.isInternal then IO.println s!"outside {n}"
    if ci matches .thmInfo _ then
      if !n.isInternal then
        if let some prev := types[ci.type]? then IO.println s!"same type {prev} {n}"
        types := types.insert ci.type n
  IO.println s!"{outside} of {decls.size} local constants outside, including generated names"
