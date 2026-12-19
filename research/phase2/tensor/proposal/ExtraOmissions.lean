module

public import Ruliology.CellularAutomata.Rule30DiagonalReversal
import all Ruliology.CellularAutomata.Rule30DiagonalReversal

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30DiagonalReversal
open Rule30Jen

/-! ## Extra omission tests for full histories -/

-- When the centre is white, the eastern bit can equal the previous
-- centre only in these two cases. With a nonzero first OR the second
-- case is the only one left.
private theorem terminalPair {x : Nat → Int → Bool}
    (step : ∀ t j, x (t+1) j = rule (x t (j-1)) (x t j) (x t (j+1)))
    (t : Nat) (white : x (t+1) 0 = false) (unchanged : x (t+1) 1 = x t 0) :
    eastWest x t 2 4 ∈ lastRows := by
  have start : ∀ a b c d : Bool, rule a b c = false → rule b c d = b →
      [d,c,b,a] ∈ lastRows := by decide
  apply start (x t (-1)) (x t 0) (x t 1) (x t 2)
  · exact (step t 0).symm.trans white
  · exact (step t 1).symm.trans unchanged

private def singleLastRow : List (List Bool) := [[false,false,true,true]]

private theorem terminalSingle {x : Nat → Int → Bool}
    (step : ∀ t j, x (t+1) j = rule (x t (j-1)) (x t j) (x t (j+1)))
    (t : Nat) (white : x (t+1) 0 = false) (unchanged : x (t+1) 1 = x t 0)
    (h1 : previousOr x (t+1) 1 = true) :
    eastWest x t 2 4 ∈ singleLastRow := by
  have start : ∀ a b c d : Bool, rule a b c = false → rule b c d = b →
      (a || b) = true → [d,c,b,a] ∈ singleLastRow := by decide
  apply start (x t (-1)) (x t 0) (x t 1) (x t 2)
  · exact (step t 0).symm.trans white
  · exact (step t 1).symm.trans unchanged
  · exact h1

-- Surviving rows at successive backward steps: 1, 1, 0.
set_option maxHeartbeats 2000000 in
private theorem omit110Empty :
    predecessors (predecessors singleLastRow (some true)) (some false) = [] := by
  decide +kernel

/-- On a white date, the OR pattern `110` in order of increasing
depth determines the eastern input from the preceding centre. -/
theorem omit110 {x : Nat → Int → Bool}
    (step : ∀ t j, x (t+1) j = rule (x t (j-1)) (x t j) (x t (j+1)))
    {v : Nat} (hv : 3 ≤ v) (white : x v 0 = false)
    (h1 : previousOr x v 1 = true)
    (h2 : previousOr x v 2 = true)
    (h3 : previousOr x v 3 = false) :
    x v 1 ≠ x (v-1) 0 := by
  intro unchanged
  obtain ⟨t,rfl⟩ : ∃ t, v=t+3 := ⟨v-3,by omega⟩
  have r1 := terminalSingle step (t+2) white unchanged h1
  have r2 := survives step (t+1) 2 4 (some true) r1 (by
    intro z hz
    cases hz
    exact h2)
  have r3 := survives step t 3 6 (some false) r2 (by
    intro z hz
    cases hz
    exact h3)
  rw [omit110Empty] at r3
  exact List.not_mem_nil r3

-- Surviving rows at successive backward steps: 2, 4, 4, 0.
set_option maxHeartbeats 2000000 in
private theorem omitAny100Empty :
    predecessors (predecessors (predecessors lastRows (some true)) (some false)) (some false) = [] := by
  decide +kernel

/-- On a white date, the OR pattern `?100` in order of increasing
depth determines the eastern input from the preceding centre. -/
theorem omitAny100 {x : Nat → Int → Bool}
    (step : ∀ t j, x (t+1) j = rule (x t (j-1)) (x t j) (x t (j+1)))
    {v : Nat} (hv : 4 ≤ v) (white : x v 0 = false)
    (h2 : previousOr x v 2 = true)
    (h3 : previousOr x v 3 = false)
    (h4 : previousOr x v 4 = false) :
    x v 1 ≠ x (v-1) 0 := by
  intro unchanged
  obtain ⟨t,rfl⟩ : ∃ t, v=t+4 := ⟨v-4,by omega⟩
  have r1 := terminalPair step (t+3) white unchanged
  have r2 := survives step (t+2) 2 4 (some true) r1 (by
    intro z hz
    cases hz
    exact h2)
  have r3 := survives step (t+1) 3 6 (some false) r2 (by
    intro z hz
    cases hz
    exact h3)
  have r4 := survives step t 4 8 (some false) r3 (by
    intro z hz
    cases hz
    exact h4)
  rw [omitAny100Empty] at r4
  exact List.not_mem_nil r4

-- Surviving rows at successive backward steps: 1, 1, 4, 16, 15, 37, 0.
set_option maxHeartbeats 2000000 in
private theorem omit11AnyAny010Empty :
    predecessors (predecessors (predecessors
      (predecessors (predecessors (predecessors singleLastRow (some true)) none) none) (some false)) (some true)) (some false) = [] := by
  decide +kernel

/-- On a white date, the OR pattern `11??010` in order of increasing
depth determines the eastern input from the preceding centre. -/
theorem omit11AnyAny010 {x : Nat → Int → Bool}
    (step : ∀ t j, x (t+1) j = rule (x t (j-1)) (x t j) (x t (j+1)))
    {v : Nat} (hv : 7 ≤ v) (white : x v 0 = false)
    (h1 : previousOr x v 1 = true)
    (h2 : previousOr x v 2 = true)
    (h5 : previousOr x v 5 = false)
    (h6 : previousOr x v 6 = true)
    (h7 : previousOr x v 7 = false) :
    x v 1 ≠ x (v-1) 0 := by
  intro unchanged
  obtain ⟨t,rfl⟩ : ∃ t, v=t+7 := ⟨v-7,by omega⟩
  have r1 := terminalSingle step (t+6) white unchanged h1
  have r2 := survives step (t+5) 2 4 (some true) r1 (by
    intro z hz
    cases hz
    exact h2)
  have r3 := survives step (t+4) 3 6 none r2 (by simp)
  have r4 := survives step (t+3) 4 8 none r3 (by simp)
  have r5 := survives step (t+2) 5 10 (some false) r4 (by
    intro z hz
    cases hz
    exact h5)
  have r6 := survives step (t+1) 6 12 (some true) r5 (by
    intro z hz
    cases hz
    exact h6)
  have r7 := survives step t 7 14 (some false) r6 (by
    intro z hz
    cases hz
    exact h7)
  rw [omit11AnyAny010Empty] at r7
  exact List.not_mem_nil r7

end Ruliology.CellularAutomata.Rule30DiagonalReversal
