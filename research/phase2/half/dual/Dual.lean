module
public import Tally

/-! The two targets in the integer formulation supplied by Gemini, including
restarts on the single-founder trajectory. Count black minus white. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Dual
open Rule30Tally

/-- Count 0000 minus 1001 every other tick, starting at tick a. -/
def A (a m : Nat) : Int := -prefixSum (fun i => score (a+2*i)) m

theorem block (a m : Nat) :
    D (a+2*m) - D a = 2*(2*(m : Int) - A a m) := by
  unfold A
  induction m with
  | zero => simp [prefixSum]
  | succ m ih =>
    have h := pair (a+2*m)
    rw [show a+2*(m+1) = a+2*m+1+1 by omega, step, step, prefixSum]
    omega

theorem oddBlock (a m : Nat) :
    D (a+2*m+1) - D a = -(2*(a : Int)+1) - 2*(A a m - B (a+2*m)) := by
  have h := block a m
  rw [step, margin]
  omega

theorem dual (a m : Nat) :
    A a m - B (a+2*m) = A (a+1) m - 2*(m : Int) - B a := by
  have h := block (a+1) m
  rw [show a+1+2*m = a+2*m+1 by omega, step a, margin] at h
  have u := oddBlock a m
  omega

theorem first (a m : Nat) :
    A a m = 2*(m : Int) ↔ D (a+2*m) = D a := by
  have h := block a m
  omega

theorem second (a m : Nat) :
    A a m = B (a+2*m) ↔ D (a+2*m+1) = D a - (2*(a : Int)+1) := by
  have h := oddBlock a m
  omega

theorem oddTarget (m : Nat) :
    A 0 m = B (2*m) ↔ A 1 m = 2*(m : Int) + 1 := by
  have h := dual 0 m
  simp only [Nat.zero_add, show B 0 = 1 by decide] at h
  omega

theorem oneWhite (m : Nat) :
    A 0 m = B (2*m) ↔ D (2*m+1) = -1 := by
  simpa [show D 0 = 0 from rfl] using second 0 m

end Ruliology.CellularAutomata.Rule30Dual
