import FlipRecord

/-! The first deficient matching horizon has an actual isolated minority
seed. These six trajectories are checked directly, independent of the
ring enumeration and matching algorithm. -/
namespace AdaptiveMatchingWitness
open FlipRecord (Row flip pairWord)
open Ruliology.CellularAutomata.Rule30Realization (evol)

def seed (q : Int) := decide (q = -3 ∨ q = -1 ∨ q = 2)

def history (x : Row) := List.ofFn (pairWord x 4)
def observed := [(true,false),(true,true),(true,false),(true,true),(false,false)]

/-- On the whole-line finite seed {−3,−1,2} the next target is black. -/
theorem reference : history seed=observed ∧ evol seed 5 0=true := by decide

/-- Flipping *any* of the five eligible eastern bits leaves the next
answer black, regardless of whether it changes the observed five pairs. -/
theorem isolated : ∀ j : Fin 5, evol (flip seed (j.val+1:Nat)) 5 0=true := by decide

/-- The observation still admits white. Flipping sites 2 and 3 together
preserves all ten observed past cells and reverses the next answer. -/
theorem two_flips : history (flip (flip seed 2) 3)=observed ∧
    evol (flip (flip seed 2) 3) 5 0=false := by decide

end AdaptiveMatchingWitness
