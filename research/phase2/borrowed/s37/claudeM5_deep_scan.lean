/-
claudeM5: list every declaration of a compiled module that the kernel rejects at a given recursion depth.

Lean's `Kernel.Environment.replay` (Lean/Replay.lean) stops at the first rejection. This copy of it records the
rejected name instead, adds that declaration without checking so that later ones can be tried, and goes on. The
module is loaded as the kit's Check.lean loads it. `MAXRECDEPTH` is passed to the kernel's `addDeclCore`; Lean's own
replay passes 0. Calibrated against LeanLink's in-process KernelCheck on a test file, to find what a notebook will
reject.
Usage (from the kit's lean/): lake env lean --run claudeM5_deep_scan.lean MODULE MAXRECDEPTH
-/
import Lean
open Lean

namespace DeepScan

structure State where
  env : Kernel.Environment
  remaining : NameSet := {}
  pending : NameSet := {}
  rejected : Array (Name × String) := #[]

abbrev M := ReaderT (Std.HashMap Name ConstantInfo × USize) <| StateRefT State IO

def isTodo (name : Name) : M Bool := do
  let r := (← get).remaining
  if r.contains name then
    modify fun s => { s with remaining := s.remaining.erase name, pending := s.pending.insert name }
    return true
  return false

def addDecl (name : Name) (d : Declaration) : M Unit := do
  let depth := (← read).2
  match (← get).env.addDeclCore 0 depth d (cancelTk? := none) with
  | .ok env => modify fun s => { s with env := env }
  | .error ex =>
    let msg := (← ex.toMessageData {} |>.toString)
    modify fun s => { s with rejected := s.rejected.push (name, msg) }
    match (← get).env.addDeclWithoutChecking d with
    | .ok env => modify fun s => { s with env := env }
    | .error _ => throw <| IO.userError s!"could not add {name} even without checking"

mutual
partial def replayConstant (name : Name) : M Unit := do
  if ← isTodo name then
    let some ci := (← read).1[name]? | unreachable!
    replayConstants ci.getUsedConstantsAsSet
    if (← get).pending.contains name then
      match ci with
      | .defnInfo info => addDecl name (Declaration.defnDecl info)
      | .thmInfo info =>
        if let some (.thmInfo info') := (← get).env.find? ci.name then
          if info.name == info'.name && info.type == info'.type && info.levelParams == info'.levelParams &&
              info.all == info'.all then return
        addDecl name (Declaration.thmDecl info)
      | .axiomInfo info => addDecl name (Declaration.axiomDecl info)
      | .opaqueInfo info => addDecl name (Declaration.opaqueDecl info)
      | .inductInfo info =>
        let all ← info.all.mapM fun n => do pure ((← read).1[n]!)
        for o in all do
          modify fun s => { s with remaining := s.remaining.erase o.name, pending := s.pending.erase o.name }
        let ctorInfo ← all.mapM fun ci => do
          pure (ci, ← ci.inductiveVal!.ctors.mapM fun n => do pure ((← read).1[n]!))
        for (_, ctors) in ctorInfo do
          for ctor in ctors do replayConstants ctor.getUsedConstantsAsSet
        let types : List InductiveType := ctorInfo.map fun ⟨ci, ctors⟩ =>
          { name := ci.name, type := ci.type, ctors := ctors.map fun ci => { name := ci.name, type := ci.type } }
        addDecl name (Declaration.inductDecl info.levelParams info.numParams types false)
      | .ctorInfo _ | .recInfo _ => pure ()
      | .quotInfo _ => replayConstant `Eq; addDecl name Declaration.quotDecl
      modify fun s => { s with pending := s.pending.erase name }

partial def replayConstants (names : NameSet) : M Unit := do
  for n in names do replayConstant n
end

end DeepScan

unsafe def main (args : List String) : IO UInt32 := do
  let module := args[0]!.toName
  let depth : USize := (args[1]!.toNat!).toUSize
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
  let mut newConstants : Std.HashMap Name ConstantInfo := {}
  let last := parts[parts.size - 1]'(by omega)
  for name in last.1.constNames, ci in last.1.constants do
    newConstants := newConstants.insert name ci
  let mut remaining : NameSet := ∅
  for (n, ci) in newConstants.toList do
    if !ci.isUnsafe && !ci.isPartial then remaining := remaining.insert n
  let (_, st) ← StateRefT'.run (s := ({ env := env.toKernelEnv, remaining } : DeepScan.State)) do
    ReaderT.run (r := (newConstants, depth)) do
      for n in remaining do DeepScan.replayConstant n
  IO.println s!"{module} at maxRecDepth {depth}: {newConstants.size} constants, {st.rejected.size} rejected"
  for (n, m) in st.rejected do
    IO.println s!"  {n}: {(m.splitOn "\n").headD ""}"
  return 0
