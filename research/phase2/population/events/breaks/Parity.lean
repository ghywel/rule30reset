module

public import Three

/-!
# Empty events at the sides of a centre life

Column j is the centre under study. Date s names an outgoing transition,
from row s to row s+1. Values 0 and 1 denote white and black.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EventWords
open Rule30Jen

def emptyAt (x : History) (s : Nat) (j : Int) : Bool :=
  !(x s j || x (s+1) j)

/-- Number of empty transitions leaving the N rows beginning at s. -/
def emptyCount (x : History) (s : Nat) (j : Int) : Nat → Nat
  | 0 => 0
  | n+1 => emptyCount x s j n + (emptyAt x (s+n) j).toNat

variable {x : History} {j : Int} {s L : Nat}

/-- On a centre birth, the western empty needs both a second black and
a black eastern neighbour at launch. -/
theorem west_birth (law : Law x) (white : x s j = false) (born : x (s+1) j = true) :
    emptyAt x s (j-1) = (x (s+2) j && x s (j+1)) := by
  have a := law s j
  rw [white, born] at a
  rw [emptyAt, law (s+1) j, born]
  revert a
  generalize x s (j-1)=a
  generalize x (s+1) (j-1)=b
  generalize x s (j+1)=c
  generalize x (s+1) (j+1)=d
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- At a black centre the western empty occurs exactly at a triple black. -/
theorem west_life (law : Law x) (black : x s j = true) :
    emptyAt x s (j-1) = (x (s+1) j && x (s+2) j) := by
  rw [emptyAt, law (s+1) j, law s j, black]
  generalize x s (j-1)=a
  generalize x (s+1) (j-1)=b
  generalize x s (j+1)=c
  generalize x (s+1) (j+1)=d
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Starting at a white centre and advancing through L blacks, the
eastern endpoint is black exactly when L plus the eastern empty count
is even. No endpoint colour is required at the centre. -/
theorem east_parity (law : Law x) (white : x s j = false)
    (life : ∀ k, k<L → x (s+k+1) j = true) :
    x (s+L+1) (j+1) = true ↔ (L + emptyCount x s (j+1) (L+1)) % 2 = 0 := by
  induction L with
  | zero =>
    simp only [Nat.add_zero, emptyCount, emptyAt, law s (j+1), Int.add_sub_cancel, white]
    generalize x s (j+1)=a
    generalize x s (j+1+1)=b
    cases a <;> cases b <;> decide
  | succ L ih =>
    have p := ih (fun i hi => life i (by omega))
    rw [emptyCount, emptyAt, ← Nat.add_assoc, law (s+L+1) (j+1), Int.add_sub_cancel,
      life L (by omega)]
    generalize x (s+L+1) (j+1) = a at p ⊢
    generalize x (s+L+1) (j+1+1) = b
    cases a <;> cases b <;> simp [rule] at p ⊢ <;> omega

/-- A life followed, after one white, by a life of at least two ticks.
The western interruption on that next birth is fixed by one parity. -/
theorem west_parity (law : Law x) (white : x s j = false)
    (life : ∀ k, k<L → x (s+k+1) j = true) (death : x (s+L+1) j = false)
    (born : x (s+L+1+1) j = true) (lived : x (s+L+1+2) j = true) :
    emptyAt x (s+L+1) (j-1) = true ↔ (L + emptyCount x s (j+1) (L+1)) % 2 = 0 := by
  rw [west_birth law death born, lived, Bool.true_and]
  exact east_parity law white life

end Ruliology.CellularAutomata.Rule30EventWords
