/- claudeM5 (S58 assembly): compare the portal source's declarations with the kit's, up to the namespace move.
   Every constant name is put in a canonical form (Rule30Submission.Rule30X.* becomes
   Ruliology.CellularAutomata.Rule30X.*; a private name keeps only its user name), then each declaration's type and
   value are hashed after the same renaming.
   usage: lean --run fidelity.lean MODULE OUT.tsv            -- the module's own constants
          lean --run fidelity.lean MODULE OUT.tsv NAMES.tsv  -- the listed canonical names, looked up anywhere -/
import Lean
open Lean

def moved : List String :=
  ["SuperluminalWaves", "WhiteTenWall", "EvasivenessCertificate", "AlternatingPreimageSync", "ErrorEdge",
   "ForcingSets", "EdgeLocation", "RootedWhiteReturns", "RecurrentStrip", "RelaxedWindows",
   "DoublingLanes", "FirstLossBounds", "ReusableWire", "EffectiveCyclicStrips", "DrivenWest",
   "DrivenWindow", "DrivenLogWindow", "PeriodThreeCoupledEntry", "PeriodFourCoupled0011", "ClockReach",
   "BlackClockReach", "CoupledClockEntry", "DrivenClockWindow"]

def ren0 (n : Name) : Name :=
  match n.components with
  | (.str .anonymous "Rule30Submission") :: (.str .anonymous m) :: rest =>
    if moved.any (fun x => "Rule30" ++ x == m) then
      rest.foldl (fun acc c => acc ++ c) (`Ruliology.CellularAutomata ++ Name.mkSimple m)
    else n
  | _ => n

def canon (n : Name) : Name :=
  if isPrivateName n then `_priv ++ ren0 (privateToUserName n) else ren0 n

def kind : ConstantInfo → String
  | .defnInfo _ => "def" | .thmInfo _ => "thm" | .axiomInfo _ => "axiom" | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot" | .inductInfo _ => "induct" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

def canonE (e : Expr) : Expr := e.replace fun
  | .const n us => some (.const (canon n) us)
  | _ => none

def isAux (n0 : Name) : Bool :=
  let n := privateToUserName n0
  n.components.any (fun c => match c with
    | .str _ s => s.startsWith "_" || s.startsWith "match_" || s.startsWith "proof_" || s.startsWith "eq_" ||
        ["casesOn", "recOn", "rec", "below", "brecOn", "binductionOn", "noConfusion", "noConfusionType", "ibelow",
         "ctorIdx", "sizeOf_spec", "injEq", "inj", "induct", "fun_cases", "splitter"].contains s
    | .num _ _ => true
    | .anonymous => false)

def uses (ci : ConstantInfo) : String :=
  let v := match ci with
    | .defnInfo d => some d.value | .thmInfo d => some d.value | .opaqueInfo d => some d.value | _ => none
  match v with
  | none => "-"
  | some e =>
    let l := (canonE e).getUsedConstants.toList.filter (fun n => !isAux n) |>.map toString
    toString (hash (l.toArray.qsort (· < ·)).toList)

def row (n : Name) (ci : ConstantInfo) : String :=
  let v := match ci with
    | .defnInfo d => toString (canonE d.value).hash
    | .thmInfo d => toString (canonE d.value).hash
    | .opaqueInfo d => toString (canonE d.value).hash
    | _ => "-"
  s!"{canon n}\t{kind ci}\t{(canonE ci.type).hash}\t{v}\t{uses ci}\t{isAux n}"

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let module := args[0]!.toName
  let mFile ← findOLean module
  let mut fnames := #[mFile]
  for level in [OLeanLevel.server, OLeanLevel.private] do
    let p := level.adjustFileName mFile
    if ← p.pathExists then fnames := fnames.push p
  let parts ← readModuleDataParts fnames
  let some last := parts.back? | throw <| IO.userError "no module data"
  let some (mod, _) := parts[0]? | throw <| IO.userError "no module data"
  let mut lines : Array String := #[]
  if args.length > 2 then
    let want := (← IO.FS.lines args[2]!).foldl (fun s l => s.insert ((l.splitOn "\t").head!)) ({} : Std.HashSet String)
    let (_, s) ← importModulesCore mod.imports |>.run
    let env ← finalizeImport s mod.imports {} 0 false false (isModule := true)
    let mut all : Array (Name × ConstantInfo) := #[]
    for name in last.1.constNames, ci in last.1.constants do all := all.push (name, ci)
    for (n, ci) in env.constants.toList do all := all.push (n, ci)
    for (n, ci) in all do
      if want.contains (toString (canon n)) then lines := lines.push (row n ci)
  else
    for name in last.1.constNames, ci in last.1.constants do lines := lines.push (row name ci)
  let sorted := (lines.qsort (· < ·)).toList
  IO.FS.writeFile args[1]! (String.intercalate "\n" sorted ++ "\n")
  IO.println s!"{lines.size} rows"
  return 0
