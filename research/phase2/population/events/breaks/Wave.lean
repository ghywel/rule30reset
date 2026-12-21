module
public import Three

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EventWords.EastClock
open Rule30Jen

def wave (p : Int) : Bool := decide (p%5 < 3)

theorem wave_step (p : Int) :
    wave (p+2) = rule (wave (p-1)) (wave p) (wave (p+1)) := by
  have h : p%5=0 ∨ p%5=1 ∨ p%5=2 ∨ p%5=3 ∨ p%5=4 := by omega
  have a : wave (p+2) = wave (p%5+2) := by simp [wave, Int.emod_add_emod]
  have b : wave (p+1) = wave (p%5+1) := by simp [wave, Int.emod_add_emod]
  have c : wave (p-1) = wave (p%5-1) := by
    simp only [wave, decide_eq_decide]
    omega
  have d : wave p = wave (p%5) := by simp [wave]
  rw [a,b,c,d]
  rcases h with h|h|h|h|h <;> rw [h] <;> decide

/-- At the first difference the actual bit is already known.
The five bits following it suffice, even if the difference is masked. -/
def weight (q : Int) (z : Int → Bool) : Nat :=
  if q%5 = 0 then 2 else if q%5 = 1 then 4 else
  if q%5 = 3 then 3 else if q%5 = 4 then 0 else
  if !z 1 then 1 else if z 2 || z 3 then 11 else
  if z 4 then 16 else if z 5 then 21 else 11

def clock (n : Nat) : Nat := if n ≤ 4 then n-2 else n-4

/-- j is the monitored site, p its phase and u the distance to
the first difference strictly to its east. Time counts the arrival tick. -/
def time (r : Int → Bool) (j p : Int) (u : Nat) : Nat :=
  clock (3*u + weight (p+u) (fun k => r (j+u+k)))

theorem time_pos (r : Int → Bool) (j p : Int) {u : Nat} (pos : 0 < u) :
    0 < time r j p u := by
  unfold time clock
  split <;> omega

end Ruliology.CellularAutomata.Rule30EventWords.EastClock
