module
public import Choice

/-!
# Which other column pays for postponing the break?
These are local identities. They need neither a travelling word nor a quiet past.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EventWords.Choice
open Rule30Jen

def Empty (x : History) (s : Nat) (j : Int) := x s j=false ∧ x (s+1) j=false

variable {x : History} {s : Nat}

/-- At a 100 row C and E both begin white. With C then black the
next two readings of E use at most two more eastern sites. -/
theorem echoes (law : Law x) (c : x s 0=false) (e : x s 1=false)
    (b : x (s+1) 0=true) :
    (x (s+2) 1 = !(x s 2 || x s 3)) ∧ (x (s+2) 0=true → x (s+3) 1=x s 2) := by
  have a : x (s+1) 1 = x s 2 := by rw [law];simp [c,e,rule]
  have d : x (s+1) 2 = (x s 2 || x s 3) := by rw [law];simp [e,rule]
  have u : x (s+2) 1 = !(x s 2 || x s 3) := by
    rw [law (s+1)];simp [b,a,d,rule]
  refine ⟨u,?_⟩
  intro h
  rw [law (s+2),show (1:Int)+1=2 by rfl,law (s+1) 2]
  simp only [Int.reduceAdd,Int.reduceSub,h,u,a,d]
  cases x s 2 <;> cases x s 3 <;> cases x (s+1) 3 <;> rfl

/-- Demand bBa. Survival at C is equivalent to a simultaneous earlier
interruption at both +1 and +2. -/
theorem short_transfer (law : Law x) (c : x s 0=false) (e : x s 1=false)
    (b : x (s+1) 0=true) (z : x (s+2) 0=false) (w : x (s+2) (-1)=false) :
    x (s+3) 0=true ↔ Empty x s 1 ∧ Empty x s 2 := by
  rw [West.centre_step law (s+2),w,z,(echoes law c e b).1]
  simp [Empty,law s,rule,e,c]

/-- Demand bBBb. Survival at C is equivalent to a single earlier
interruption at +1, irrespective of +2. -/
theorem long_transfer (law : Law x) (c : x s 0=false) (e : x s 1=false)
    (b : x (s+1) 0=true) (a : x (s+2) 0=true)
    (z : x (s+3) 0=false) (w : x (s+3) (-1)=true) :
    x (s+4) 0=true ↔ Empty x s 1 := by
  rw [West.centre_step law (s+3),w,z,(echoes law c e b).2 a]
  simp [Empty,law s,rule,e,c]

end Ruliology.CellularAutomata.Rule30EventWords.Choice
