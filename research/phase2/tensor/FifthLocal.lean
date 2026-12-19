module

public import Ruliology.CellularAutomata.Rule30WhitePhaseComplexity

/-!
# Five sites at a white run

The fourth western site works at the first white tick except for
a correction supplied by a preceding white two blacks back.
When a run begins after two blacks, the fifth western site instead
handles a short run before two more blacks, or copies the third white
of a long run together with sites −3 and −4.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Entry
open Rule30Jen Rule30Prize

private theorem westBits : ∀ v x a b y z z₁ z₂ : Bool,
    let x₁ := rule v x a
    let a₁ := rule x a b
    let b₁ := rule a b y
    let y₁ := rule b y z
    let a₂ := rule x₁ a₁ b₁
    let b₂ := rule a₁ b₁ y₁
    let y₂ := rule b₁ y₁ z₁
    let b₃ := rule a₂ b₂ y₂
    y₂ = true → rule b₂ y₂ z₂ = false →
      v = (y₁ ^^ b₃ ^^ ((!y₁) || y || b)) := by
  decide +kernel

/-- At a black-to-white change, the last OR can depend on site −1
only when the three previous centre bits, in time order, are 011. -/
theorem fifthWest (s : Nat) (prev : cell (s+2) 0 = true) (white : cell (s+3) 0 = false) :
    cell s (-4) = (cell (s+1) 0 ^^ cell (s+3) (-1) ^^
      ((!cell (s+1) 0) || cell s 0 || cell s (-1))) :=
  westBits (cell s (-4)) (cell s (-3)) (cell s (-2)) (cell s (-1))
    (cell s 0) (cell s 1) (cell (s+1) 1) (cell (s+2) 1) prev white

private theorem runBits : ∀ u v x a b y z z₁ z₂ w₂ z₄ : Bool,
    let v₁ := rule u v x
    let x₁ := rule v x a
    let a₁ := rule x a b
    let b₁ := rule a b y
    let y₁ := rule b y z
    let x₂ := rule v₁ x₁ a₁
    let a₂ := rule x₁ a₁ b₁
    let b₂ := rule a₁ b₁ y₁
    let y₂ := rule b₁ y₁ z₁
    let a₃ := rule x₂ a₂ b₂
    let b₃ := rule a₂ b₂ y₂
    let y₃ := rule b₂ y₂ z₂
    let z₃ := rule y₂ z₂ w₂
    let b₄ := rule a₃ b₃ y₃
    let y₄ := rule b₃ y₃ z₃
    let y₅ := rule b₄ y₄ z₄
    y = true → y₁ = true → y₂ = false →
      (y₃ = true → y₄ = true → u = (y₅ ^^ b₂)) ∧
      (y₃ = false → y₄ = true → y₅ = true → u = b₂) ∧
      (y₃ = false → y₄ = false → x₂ = b₄ ∧ v₁ = !b₄ ∧ u = b₄) := by
  decide +kernel

/-- With 11 on each side of a single white, the next centre
after the second 11 gives the sign. -/
theorem fifthOne (s : Nat) (p : cell s 0 = true) (q : cell (s+1) 0 = true)
    (r : cell (s+2) 0 = false) (h : cell (s+3) 0 = true) (k : cell (s+4) 0 = true) :
    cell s (-5) = (cell (s+5) 0 ^^ cell (s+2) (-1)) :=
  (runBits (cell s (-5)) (cell s (-4)) (cell s (-3)) (cell s (-2)) (cell s (-1))
    (cell s 0) (cell s 1) (cell (s+1) 1) (cell (s+2) 1) (cell (s+2) 2)
    (cell (s+4) 1) p q r).1 h k

/-- With 11 on each side of two whites, the first has an exact copy. -/
theorem fifthTwo (s : Nat) (p : cell s 0 = true) (q : cell (s+1) 0 = true)
    (r : cell (s+2) 0 = false) (h : cell (s+3) 0 = false) (k : cell (s+4) 0 = true)
    (l : cell (s+5) 0 = true) : cell s (-5) = cell (s+2) (-1) :=
  (runBits (cell s (-5)) (cell s (-4)) (cell s (-3)) (cell s (-2)) (cell s (-1))
    (cell s 0) (cell s 1) (cell (s+1) 1) (cell (s+2) 1) (cell (s+2) 2)
    (cell (s+4) 1) p q r).2.1 h k l

/-- Three whites after 11 give copies of the third at −3, −4 and −5. -/
theorem fifthThree (s : Nat) (p : cell s 0 = true) (q : cell (s+1) 0 = true)
    (r : cell (s+2) 0 = false) (h : cell (s+3) 0 = false) (k : cell (s+4) 0 = false) :
    cell (s+2) (-3) = cell (s+4) (-1) ∧ cell (s+1) (-4) = !cell (s+4) (-1) ∧
    cell s (-5) = cell (s+4) (-1) :=
  (runBits (cell s (-5)) (cell s (-4)) (cell s (-3)) (cell s (-2)) (cell s (-1))
    (cell s 0) (cell s 1) (cell (s+1) 1) (cell (s+2) 1) (cell (s+2) 2)
    (cell (s+4) 1) p q r).2.2 h k

end Ruliology.CellularAutomata.Rule30Entry
