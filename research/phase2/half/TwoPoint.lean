module

public import Ruliology.CellularAutomata.Rule30Prize

/-! Two 16-periodic initial rows agree on all cyclic black-pair counts.
One Rule 30 step gives opposite majorities. These are periodic backgrounds. -/

@[expose] public section
namespace Ruliology.CellularAutomata.HalfStudy

abbrev Row := Fin 16 → Bool

/-- Site zero is the westernmost bit of the displayed period. -/
def A (i : Fin 16) : Bool := (0b1001001010011110 : Nat).testBit (15 - i.val)
def B (i : Fin 16) : Bool := (0b1011011010000110 : Nat).testBit (15 - i.val)

def population (x : Row) : Nat := ((List.finRange 16).filter x).length

/-- Addition in Fin 16 wraps around the period. -/
def pairs (x : Row) (d : Fin 16) : Nat :=
  population fun i => x i && x (i + d)

def child (x : Row) : Row :=
  fun i => Rule30Jen.rule (x (i - 1)) (x i) (x (i + 1))

/-- Exact half density and every two-point count leave the next majority undecided. -/
theorem twoPoint :
    population A = 8 ∧ population B = 8 ∧
    (∀ d : Fin 16, pairs A d = pairs B d) ∧
    population (child A) = 11 ∧ population (child B) = 7 := by
  decide +kernel

end Ruliology.CellularAutomata.HalfStudy
