module
public import Branches
import all Panels

/-!
# A single seed exhibits all four combinations on the same joint past

In chronological order, the past west is 0010 and the centre through now
is 11100. Every possible pair of current neighbours is realized.
-/

namespace Ruliology.CellularAutomata.Rule30Branches
open Rule30Jen Rule30DiagonalReversal.Panels

public def squareDate : Bool → Bool → Nat
  | false, false => 87
  | false, true => 32
  | true, false => 7
  | true, true => 69

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

public theorem square : ∀ a b, let t := squareDate a b
    4 ≤ t ∧ (∀ j : Fin 5, C (t-j.val) = decide (2 ≤ j.val)) ∧
    (∀ j : Fin 4, W (t-(j.val+1)) = decide (j.val=1)) ∧
    face t = (false,a,b) ∧ C (t+1) = (a ^^ b) := by
  unfold face W C Y Rule30MaskedJen.orCol
  rw [← seed]
  decide +kernel

public theorem commonPast (a b c d : Bool) :
    Past true 4 (squareDate a b) (squareDate c d) := by
  obtain ⟨i,u,v,_⟩ := square a b
  obtain ⟨j,h,k,_⟩ := square c d
  refine ⟨i,j,fun s l => (u ⟨s,by omega⟩).trans (h ⟨s,by omega⟩).symm,?_⟩
  intro _ s l r
  have e := (v ⟨s-1,by omega⟩).trans (k ⟨s-1,by omega⟩).symm
  simpa only [show s-1+1=s by omega] using e

end Ruliology.CellularAutomata.Rule30Branches
