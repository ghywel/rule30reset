import Ruliology.CellularAutomata.Rule30SharpPrefix
import Ruliology.CellularAutomata.Rule30WallPotential

/- Independent release checks, outside the submission. -/
namespace PrefixReview
open Ruliology.CellularAutomata Rule30Realization Rule30SharpPrefix

def initial (extra : Bool) (i : Int) : Bool :=
  decide (i = -6 ∨ i = -4 ∨ i = -2 ∨ i = 0) || (extra && decide (i = -10))

def readings (extra : Bool) :=
  (List.range 11).map fun t => evol (initial extra) t 0

def picture (extra : Bool) :=
  ([-1,0,1] : List Int).map fun i => evol (initial extra) 9 i

/-- The same centre and east, different west and different final reading. -/
theorem west_matters :
    readings false = List.replicate 8 true ++ [false,false,true] ∧
    readings true = List.replicate 8 true ++ [false,false,false] ∧
    picture false = [false,false,true] ∧ picture true = [true,false,true] := by
  decide +kernel

/-- Check the stated application of the merged bound, including m = 0 and 1. -/
theorem refined (m : Nat) : cost m ≤ (82*m+87)/13 := by
  let b := fun k : Nat => (82*k+87)/13
  have mono : ∀ i j, i ≤ j → b i ≤ b j := by unfold b; intros; omega
  apply (budget_iff b mono).mpr _ m
  refine ⟨by decide, (builds_iff _).mpr ?_⟩
  intro k
  split
  · exact (H_le_iff k _).mpr (nine k)
  · have h := (builds_iff _).mp Rule30WallPotential.Refined.builds k
    dsimp [b] at *
    omega

end PrefixReview
