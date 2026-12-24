/- claudeM5 (S58 assembly): every constant reached from the listed names in the given modules, with module and
   structural hashes. usage: lean --run reach58.lean OUT.tsv NAMES.txt closure|lookup MODULE... -/
import Lean
open Lean

def kind : ConstantInfo → String
  | .defnInfo _ => "def" | .thmInfo _ => "thm" | .axiomInfo _ => "axiom" | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot" | .inductInfo _ => "induct" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

def valHash (ci : ConstantInfo) : UInt64 := match ci with
  | .defnInfo d => d.value.hash | .opaqueInfo d => d.value.hash | _ => 0

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let out := args[0]!
  let names := (← IO.FS.lines args[1]!).toList.filter (· ≠ "")
  let mods : Array Import := ((args.drop 3).map fun m => ({module := m.toName, importAll := true} : Import)).toArray
  let (_, s) ← importModulesCore mods |>.run
  let env ← finalizeImport s mods {} 0 false false (isModule := false)
  let line (n : Name) (ci : ConstantInfo) : String :=
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!.toString | none => "(own)"
    s!"{n}\t{m}\t{kind ci}\t{ci.type.hash}\t{valHash ci}"
  if args[2]! == "lookup" then
    let mut lines : Array String := #[]
    for s in names do
      match env.find? s.toName with
      | some ci => lines := lines.push (line s.toName ci)
      | none => lines := lines.push s!"{s}\tABSENT\t\t\t"
    IO.FS.writeFile out (String.intercalate "\n" lines.toList ++ "\n")
    return 0
  let mut seen : NameSet := {}
  let mut todo : Array Name := (names.map (·.toName)).toArray
  let mut lines : Array String := #[]
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throw <| IO.userError s!"unknown {n}"
    lines := lines.push (line n ci)
    let used := match ci with
      | .thmInfo d => d.type.getUsedConstants ++ d.value.getUsedConstants
      | _ => ci.getUsedConstantsAsSet.toArray
    for u in used do
      if !seen.contains u then todo := todo.push u
    if let .inductInfo info := ci then
      for c in info.ctors do if !seen.contains c then todo := todo.push c
  IO.FS.writeFile out (String.intercalate "\n" lines.toList ++ "\n")
  IO.println s!"{lines.size} constants"
  return 0
