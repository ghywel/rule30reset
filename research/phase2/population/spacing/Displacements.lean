module
public import Spacing

/-! Exact duality of ordered black and white displacements. Depths count
from zero. The alternating reference has black positions 2i and white
positions 2i+1. Before index j read the excess of whites over blacks.
A black at j moves by this excess, a white by minus the excess minus one. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Spacing
open Rule30Census

def level (x : Row) (a : Int) (n : Nat) : Int := n - 2*(count x a n : Int)

def blackAt (x : Row) (a d : Int) (j : Nat) :=
  x (a+j) && decide ((j : Int) - 2*(count x a j : Int) = d)

def whiteAt (x : Row) (a d : Int) (j : Nat) :=
  !(x (a+j)) && decide ((j : Int) - (2*((j : Int) - count x a j)+1) = d)

def hits (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => hits f n + bit (f n)

/-- Each displacement is a crossing of one fixed level of the prefix walk.
Only its two endpoints can give an unpaired crossing. -/
theorem transport (x : Row) (a d : Int) (n : Nat) :
    (hits (blackAt x a d) n : Int) - hits (whiteAt x a (-d)) n =
      (if level x a n < d then 1 else 0) - (if 0 < d then 1 else 0) := by
  induction n with
  | zero => simp [hits,level,count]
  | succ n ih =>
    have step : level x a (n+1) = level x a n + 1 - 2*(bit (x (a+n)) : Int) := by
      simp only [level,count]
      omega
    rw [hits,hits,step]
    unfold blackAt whiteAt at *
    unfold level at *
    cases x (a+n) <;> simp [bit] <;> split <;> omega

/-- With one extra black, all moves cancel in opposite pairs except
one stationary black particle. This holds even with white endpoints. -/
theorem paired (x : Row) (a d : Int) (t : Nat)
    (eq : count x a (2*t+1) = t+1) :
    hits (blackAt x a d) (2*t+1) =
      hits (whiteAt x a (-d)) (2*t+1) + (if d = 0 then 1 else 0) := by
  have h := transport x a d (2*t+1)
  have endp : level x a (2*t+1) = -1 := by unfold level; omega
  rw [endp] at h
  split <;> omega

end Ruliology.CellularAutomata.Rule30Spacing
