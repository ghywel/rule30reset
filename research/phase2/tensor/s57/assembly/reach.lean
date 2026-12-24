/- claudeM5 (S57 assembly): every constant reached from a module's own declarations, with its module and
   structural hashes. usage: lean --run reach.lean MODULE OUT.tsv
   With a third argument NAMES.txt it only looks the listed names up in the root environment
   (used at the verifier's pin): lean --run reach.lean ROOTMODULE OUT.tsv NAMES.txt -/
import Lean
open Lean

def kind : ConstantInfo → String
  | .defnInfo _ => "def" | .thmInfo _ => "thm" | .axiomInfo _ => "axiom" | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot" | .inductInfo _ => "induct" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

def valHash (ci : ConstantInfo) : UInt64 := match ci with
  | .defnInfo d => d.value.hash | .opaqueInfo d => d.value.hash | _ => 0

unsafe def loadEnv (module : Name) : IO (Environment × Std.HashMap Name ConstantInfo) := do
  let mFile ← findOLean module
  let mut fnames := #[mFile]
  for level in [OLeanLevel.server, OLeanLevel.private] do
    let p := level.adjustFileName mFile
    if ← p.pathExists then fnames := fnames.push p
  let parts ← readModuleDataParts fnames
  let some (mod, _) := parts[0]? | throw <| IO.userError "no module data"
  let (_, s) ← importModulesCore (mod.imports.push {module := module}) |>.run
  let env ← finalizeImport s (mod.imports.push {module := module}) {} 0 false false (isModule := true)
  let mut own : Std.HashMap Name ConstantInfo := {}
  let some last := parts.back? | throw <| IO.userError "no parts"
  for name in last.1.constNames, ci in last.1.constants do own := own.insert name ci
  return (env, own)

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let module := args[0]!.toName
  let out := args[1]!
  let (env, own) ← loadEnv module
  let line (n : Name) (ci : ConstantInfo) : String :=
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!.toString | none => "(own)"
    s!"{n}\t{m}\t{kind ci}\t{ci.type.hash}\t{valHash ci}"
  if h : args.length > 2 then
    let names := (← IO.FS.lines args[2]!).toList.filter (· ≠ "")
    let mut lines : Array String := #[]
    for s in names do
      let n := s.toName
      match env.find? n with
      | some ci => lines := lines.push (line n ci)
      | none => lines := lines.push s!"{n}\tABSENT\t\t\t"
    IO.FS.writeFile out (String.intercalate "\n" lines.toList ++ "\n")
    return 0
  let mut seen : NameSet := {}
  let mut todo : Array Name := own.toList.map (·.1) |>.toArray
  let mut lines : Array String := #[]
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := (own[n]?).orElse (fun _ => env.find? n) | throw <| IO.userError s!"unknown {n}"
    if !own.contains n then lines := lines.push (line n ci)
    for u in ci.getUsedConstantsAsSet do
      if !seen.contains u then todo := todo.push u
    if let .inductInfo info := ci then
      for c in info.ctors do if !seen.contains c then todo := todo.push c
  IO.FS.writeFile out (String.intercalate "\n" lines.toList ++ "\n")
  IO.println s!"{module}: {own.size} own constants reach {lines.size} imported constants"
  return 0
