import Ruliology.CellularAutomata.Rule30Realization

/-! Count agreement and site-one disagreement in the same driven Rule 30 tree.
A leaf remembers whether its parent had unequal site-one values at the reading.
Duplicate initial pairs are legal and represent integer weights. -/
namespace ContactRate

open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30Realization (rh)

abbrev Row := Int → Bool
abbrev Pair := Row × Row
abbrev Leaf := Bool × Pair

def advance (r : Row) (b : Bool) (j : Int) : Bool :=
  rule (if j = 1 then b else r (j-1)) (r j) (r (j+1))

theorem advance_rh (r : Row) (c : Nat → Bool) (t : Nat) :
    advance (rh r c t) (c t) = rh r c (t+1) := rfl

def read (r : Row) (b : Bool) := b || r 1
def contact (p : Pair) := xor (p.1 1) (p.2 1)

def child (p : Pair) (b : Bool) : Leaf :=
  (contact p, advance p.1 b, advance p.2 b)

/-- Both driver colours are available. Keep exactly the agreeing readings. -/
def children (p : Pair) : List Leaf :=
  if read p.1 false = read p.2 false then [child p false, child p true]
  else [child p true]

theorem black_driver_always_agrees (p : Pair) : read p.1 true = read p.2 true := rfl

def next (ps : List Pair) := ps.flatMap children
def contacts (leaves : List Leaf) := leaves.countP Prod.fst

/-- At a survival check, twice the incoming count equals the surviving
count plus the surviving site-one contacts. This is S(t)/S(t+1)=1+p(t)
after division by the surviving count. -/
theorem surviving_contact (ps : List Pair) :
    (next ps).length + contacts (next ps) = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have one : (children p).length + contacts (children p) = 2 := by
      cases h : p.1 1 <;> cases k : p.2 1 <;>
        simp [children, read, child, contacts, contact, h, k]
    change (children p ++ next ps).length +
      (children p ++ next ps).countP Prod.fst = 2 * (ps.length+1)
    simp only [List.length_append, List.countP_append]
    unfold contacts at one ih
    omega

def layer (initial : List Pair) : Nat → List Pair
  | 0 => initial
  | t+1 => (next (layer initial t)).map Prod.snd

/-- A finite uniform list of initial pairs, followed by fair independent
driver bits. The counts at every level use the same population of starts. -/
theorem layers_balance (initial : List Pair) (t : Nat) :
    (layer initial (t+1)).length + contacts (next (layer initial t)) =
      2*(layer initial t).length := by
  simpa only [layer, List.length_map] using surviving_contact (layer initial t)

end ContactRate
