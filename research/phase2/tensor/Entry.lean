module

public import Ruliology.CellularAutomata.Rule30WhitePhaseComplexity

/-!
# Four copies at the entrance to a white tick

At a white centre tick t = s+2, compare the previous centre with its
western neighbour. If they agree, the value at site −1 on tick t has
copies at (t,+1), (t−1,−2), (t−2,−3), up to three centre bits. A white
previous centre also supplies a copy at (t−1,+2). If the comparison
fails, the next centre fixes the value at (t,−1).

All identities are local. The Boolean lemmas quantify over arbitrary
colours, so no property of the initial seed or periodicity enters.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Entry
open Rule30Jen Rule30Prize

private theorem east : ∀ w c e : Bool, c = false → e = (rule w c e ^^ w) := by
  decide +kernel

private theorem west : ∀ b a c : Bool, a = c → b = (c ^^ rule b a c) := by
  decide +kernel

-- The six inputs are the sites −3 through +2 at the earliest tick.
-- Whiteness matters here. If c = 0 and both b and a are 1, agreement
-- would force e = 1 and hence a black centre two ticks later.
private theorem farWest : ∀ d b a c e f : Bool,
    let w := rule b a c
    let x := rule a c e
    rule w x (rule c e f) = false → w = x →
      d = (c ^^ rule (rule d b a) w x) := by
  decide +kernel

/-- The signs of the three copies are respectively the centre bits
at dates s+3, s+1 and s. -/
theorem entry (s : Nat) (white : cell (s+2) 0 = false)
    (ready : cell (s+1) (-1) = cell (s+1) 0) :
    cell (s+2) 1 = (cell (s+3) 0 ^^ cell (s+2) (-1)) ∧
    cell (s+1) (-2) = (cell (s+1) 0 ^^ cell (s+2) (-1)) ∧
    cell s (-3) = (cell s 0 ^^ cell (s+2) (-1)) :=
  ⟨east (cell (s+2) (-1)) _ (cell (s+2) 1) white,
   west (cell (s+1) (-2)) _ _ ready,
   farWest (cell s (-3)) (cell s (-2)) (cell s (-1))
     (cell s 0) (cell s 1) (cell s 2) white ready⟩

private theorem fixedEast : ∀ w c e f : Bool,
    rule w c e = false → w ≠ c → rule c e f = true := by
  decide +kernel

/-- Failure of the comparison forces the eastern neighbour black. -/
theorem stuckEast (s : Nat) (white : cell (s+2) 0 = false)
    (bad : cell (s+1) (-1) ≠ cell (s+1) 0) : cell (s+2) 1 = true :=
  fixedEast _ _ (cell (s+1) 1) (cell (s+1) 2) white bad

/-- In that case the next centre also determines the western neighbour. -/
theorem stuck (s : Nat) (white : cell (s+2) 0 = false)
    (bad : cell (s+1) (-1) ≠ cell (s+1) 0) :
    cell (s+2) (-1) = !cell (s+3) 0 := by
  change cell (s+2) (-1) = !rule (cell (s+2) (-1)) (cell (s+2) 0) (cell (s+2) 1)
  rw [white, stuckEast s white bad]
  cases cell (s+2) (-1) <;> rfl

private theorem repeatEast : ∀ w c e f : Bool,
    rule w c e = false → w = c → c = false → f = rule c e f := by
  decide +kernel

/-- Two white dates with the comparison satisfied give a fifth site. -/
theorem fifthEast (s : Nat) (white : cell (s+2) 0 = false)
    (ready : cell (s+1) (-1) = cell (s+1) 0) (prev : cell (s+1) 0 = false) :
    cell (s+1) 2 = cell (s+2) 1 :=
  repeatEast _ _ (cell (s+1) 1) (cell (s+1) 2) white ready prev

end Ruliology.CellularAutomata.Rule30Entry
