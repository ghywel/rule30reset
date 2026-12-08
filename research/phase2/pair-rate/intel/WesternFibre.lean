import FlipRecord

/-! The classical western reconstruction triangle for adjacent Rule 30
traces. The pair fibre fixes its L+2 westernmost input coordinates. -/
namespace WesternFibre
open FlipRecord (Row pairWord)
open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30Jen (rule)

private theorem reconstruct {x y : Row} {s : Nat} {p : Int}
    (middle : evol x s p = evol y s p)
    (right : evol x s (p+1) = evol y s (p+1))
    (next : evol x (s+1) p = evol y (s+1) p) :
    evol x s (p-1) = evol y s (p-1) := by
  change rule _ _ _ = rule _ _ _ at next
  simp only [rule,middle,right] at next
  cases h : (evol y s p || evol y s (p+1)) <;> simpa [h] using next

/-- The two sides of every column of the reconstructed westward triangle.
At depth k the observations cover all times 0 through L-k. -/
theorem western_triangle {x y : Row} {L : Nat} (word : pairWord x L = pairWord y L)
    (k s : Nat) (inside : s+k≤L) :
    evol x s (-(k:Int)-1) = evol y s (-(k:Int)-1) ∧
    evol x s (-(k:Int)) = evol y s (-(k:Int)) := by
  induction k generalizing s with
  | zero =>
    have h := congrFun word ⟨s,by omega⟩
    change (evol x s (-1),evol x s 0) = (evol y s (-1),evol y s 0) at h
    exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
  | succ k ih =>
    obtain ⟨middle,right⟩ := ih s (by omega)
    obtain ⟨next,_⟩ := ih (s+1) (by omega)
    have rc : evol x s (-(k:Int)-1+1) = evol y s (-(k:Int)-1+1) := by simpa using right
    have left := reconstruct middle rc next
    have e : -((k+1:Nat):Int) = -(k:Int)-1 := by omega
    rw [e]
    exact ⟨left,middle⟩

/-- Every point in the initial interval from -L-1 through zero is fixed
by the two-column word, including both endpoints. -/
theorem seed_agrees {x y : Row} {L : Nat} (word : pairWord x L = pairWord y L)
    (p : Int) (low : -(L:Int)-1 ≤ p) (high : p≤0) : x p = y p := by
  by_cases atZero : p=0
  · subst p
    exact (western_triangle word 0 0 (by omega)).2
  · let k := (-p-1).toNat
    have bound : 0+k≤L := by dsimp [k]; omega
    have coord : -(k:Int)-1=p := by dsimp [k]; omega
    have eq := (western_triangle word k 0 bound).1
    simpa only [evol,coord] using eq

end WesternFibre
