import Ruliology.CellularAutomata.Rule30CenterRuns

/-! A black run at the eastern endpoint synchronizes a strip of any width.
All sites in the strip at the final tick are then determined by the two
endpoint traces up to that tick. -/
namespace StripReset
open Ruliology.CellularAutomata
open Rule30Realization (evol)
open Rule30CenterRuns (black_triangle_evol)

/-- Two histories with identical endpoint observations through age a+n are
indistinguishable throughout the intervening strip at that age if a black
run of length d began at the eastern endpoint at a. The last observation
used in recognizing the black run is already in the past or present. -/
theorem determined (x y : Int → Bool) (w : Int) (d a n : Nat)
    (hd : 0 < d) (observed : d ≤ n+1)
    (ends : ∀ t ≤ n, evol x (a+t) w = evol y (a+t) w ∧
      evol x (a+t) (w+d) = evol y (a+t) (w+d))
    (black : ∀ j < d, evol x (a+j) (w+d) = true) :
    ∀ i : Int, w ≤ i → i ≤ w+d → evol x (a+n) i = evol y (a+n) i := by
  have other (j : Nat) (hj : j<d) : evol y (a+j) (w+d) = true :=
    (ends j (by omega)).2.symm.trans (black j hj)
  have initial (i : Int) (low : w ≤ i) (high : i ≤ w+d) : evol x a i = evol y a i := by
    by_cases edge : i=w
    · subst i
      simpa using (ends 0 (by omega)).1
    · let depth := (w+d-i).toNat
      have back : w+d-(depth:Int)=i := by dsimp [depth]; omega
      have small : a+depth<a+d := by dsimp [depth]; omega
      have h := (black_triangle_evol x (w+d) a d black depth a (by omega) small).trans
        (black_triangle_evol y (w+d) a d other depth a (by omega) small).symm
      rwa [back] at h
  have forward (j : Nat) (time : j ≤ n) : ∀ i : Int, w ≤ i → i ≤ w+d →
      evol x (a+j) i = evol y (a+j) i := by
    induction j with
    | zero => simpa using initial
    | succ j ih =>
      intro i low high
      by_cases west : i=w
      · subst i; exact (ends (j+1) time).1
      by_cases east : i=w+d
      · subst i; exact (ends (j+1) time).2
      rw [show a+(j+1)=a+j+1 by omega,evol,evol,
        ih (by omega) (i-1) (by omega) (by omega),ih (by omega) i low high,
        ih (by omega) (i+1) (by omega) (by omega)]
  exact forward n (Nat.le_refl _)

end StripReset
