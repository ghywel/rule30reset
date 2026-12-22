import Full
import Ruliology.CellularAutomata.Rule30PeriodFourLockTower

/- Review of the two prefix sets on the 0111 white date.
   Full is the unmodified source from the submission archive.
   Numbers have site 1 in the low bit. -/
open Ruliology.CellularAutomata
open Rule30Ether Rule30PeriodFourLockTower Rule30Quiet

namespace Compare

def encode : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * encode bs

/-- Enumerate the frames in InEtherWallP4 w0111 2 0. -/
def tower : List Nat :=
  let f := 0 + shiftOf w0111
  (wallStates.filter fun e => e.1 == f % 4).map fun e =>
    encode (frameAt (j0Of w0111) 2 f e.2)

def core : List Nat := lockRows.filter fun x => x != 107551026

def next (s : List Nat) : List Nat :=
  (s.flatMap fun x => (List.range 16).map fun h =>
    blocks (x + 2^27*h) 1 % 2^27).eraseDups

set_option maxHeartbeats 4000000 in
theorem differences :
    widthP4 w0111 2 = 27 ∧ tower.length = 27 ∧ lockRows.length = 27 ∧
    core.eraseDups.length = 26 ∧
    tower.filter (fun x => !lockRows.contains x) = [65607986] ∧
    lockRows.filter (fun x => !tower.contains x) = [107551026] := by
  decide +kernel

def same (s : List Nat) : Bool :=
  (next s).all core.contains && core.all (next s).contains

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem images :
    same tower ∧ same lockRows ∧ same core := by
  decide +kernel

#print axioms differences
#print axioms images
#eval tower.filter (fun x => !lockRows.contains x)
#eval lockRows.filter (fun x => !tower.contains x)
#eval core.length
end Compare
