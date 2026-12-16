/-
claudeM5: list the modules that a compiled module's own declarations depend on, through every constant
they use, transitively. S45 packet b imports the kit root `Rule30PrizeKit`, which brings Mathlib through the
kit's equivalent forms; this shows whether the proof itself reaches any of it.
The module is loaded as the kit's Check.lean loads it (after research/phase2/borrowed/s37/claudeM5_deep_scan.lean).
Usage: LEAN_PATH=... lean --run claudeM5_core_closure.lean MODULE
Prints the number of constants reached, by the first component of the defining module's name, and every
constant reached outside Init, Std, Lean and Ruliology.
-/
import Lean
open Lean

unsafe def main (args : List String) : IO UInt32 := do
  let module := args[0]!.toName
  initSearchPath (← findSysroot)
  let mFile ← findOLean module
  let mut fnames := #[mFile]
  let sFile := OLeanLevel.server.adjustFileName mFile
  if (← sFile.pathExists) then
    fnames := fnames.push sFile
    let pFile := OLeanLevel.private.adjustFileName mFile
    if (← pFile.pathExists) then fnames := fnames.push pFile
  let parts ← readModuleDataParts fnames
  if h : parts.size = 0 then throw <| IO.userError "failed to read module data" else
  let (mod, _) := parts[0]
  let (_, s) ← importModulesCore mod.imports |>.run
  let env ← finalizeImport s mod.imports {} 0 false false (isModule := true)
  let mut own : Std.HashMap Name ConstantInfo := {}
  let last := parts[parts.size - 1]'(by omega)
  for name in last.1.constNames, ci in last.1.constants do
    own := own.insert name ci
  let mut seen : NameSet := {}
  let mut todo : Array Name := own.toList.map (·.1) |>.toArray
  let mut byRoot : Std.HashMap Name Nat := {}
  let mut outside : Array (Name × Name) := #[]
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let ci? := match own[n]? with
      | some ci => some ci
      | none => env.find? n
    let some ci := ci? | throw <| IO.userError s!"unknown constant {n}"
    if !own.contains n then
      let some idx := env.getModuleIdxFor? n | throw <| IO.userError s!"no module for {n}"
      let m := env.header.moduleNames[idx.toNat]!
      let root := m.getRoot
      byRoot := byRoot.insert root (byRoot.getD root 0 + 1)
      if !([`Init, `Std, `Lean, `Ruliology].contains root) then outside := outside.push (n, m)
    for u in ci.getUsedConstantsAsSet do
      if !seen.contains u then todo := todo.push u
    if let .inductInfo info := ci then
      for c in info.ctors do
        if !seen.contains c then todo := todo.push c
  IO.println s!"{module}: {own.size} own constants reach {seen.size - own.size} imported constants"
  for (r, k) in byRoot.toList.toArray.qsort (fun a b => a.1.toString < b.1.toString) do
    IO.println s!"  {r}: {k}"
  IO.println s!"outside Init, Std, Lean and Ruliology: {outside.size}"
  for (n, m) in outside do
    IO.println s!"  {n} from {m}"
  return 0
