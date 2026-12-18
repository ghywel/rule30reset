module

public import Ruliology.CellularAutomata.Rule30PeriodTwoGapFamilies

/-!
The isolated wheel pieces X and Y in R130 give two equal-length words XY and YX.
Finite checks adapted from Tigran Nersissian with Claude, Rule30PeriodTwoSwapBlocks,
`pair_checks` at kit 1502ba0. This file proves the local tests and difference set.
It makes no claim of infinite physical realisability.
-/
@[expose] public section
namespace WheelPair128

open Ruliology.CellularAutomata
open Rule30GateTrapWords (gapWord)
open Rule30PeriodTwoWidth13 (run)
open Rule30PeriodTwoGE6Exclusions (thirtyExcludedGapWords)

def X : List Nat := [3,5,5,5]
def Y : List Nat := X ++ [3,5,5,5,5,5]
def block (choice : Bool) : List Bool :=
  (if choice then Y ++ X else X ++ Y).flatMap
    (fun g => false :: List.replicate (2*g - 1) true)

def bit (a b : Bool) (t : Nat) := (block a ++ block b).getD t false
def kick (a b : Bool) (t : Nat) := t % 2 == 0 && !bit a b t

theorem changes :
    (∀ a : Bool, (block a).length = 128) ∧
    (List.range 128).filter (fun i => bit false false i != bit true false i) = [78,82,88,92] := by
  decide +kernel

def avoided := thirtyExcludedGapWords ++
  [[3,5,5,2], [3,3,5,3], [2], [5,5,2], [3,5,5,3], [3,5,3,3]].map gapWord

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem pairs : ∀ a b : Bool,
    bit a b 0 = false ∧
    (List.range 128).all (fun r => r % 2 == 0 || bit a b r) = true ∧
    (List.range 64).all (fun r => bit a b (2*r) || bit a b (2*r+2)) = true ∧
    avoided.all (fun w => decide (w.length ≤ 65) &&
      (List.range 64).all (fun r => (List.range w.length).any (fun i =>
        (!bit a b (2*(r+i))) != w.getD i false))) = true ∧
    (List.range 129).all (fun i => (run 1 (kick a b) 10 i).isSome) = true ∧
    run 1 (kick a b) 10 128 = some 50 ∧
    (List.range 129).all (fun i => (run 1 (kick a b) 50 i).isSome) = true ∧
    run 1 (kick a b) 50 128 = some 50 := by
  decide +kernel

end WheelPair128
