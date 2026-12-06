import HybridEast
import WindowMargin

namespace DrivenWindow

open Ruliology.CellularAutomata.Rule30Jen (EventuallyPeriodic)

/-- The centre follows Rule 30, as does the entire west. The initially
white east follows Rule 90. From one black cell the centre never settles
into any temporal period. -/
theorem hybrid_centre_not_eventually_periodic :
    ¬ EventuallyPeriodic (fun t => H t 0) := by
  rintro ⟨T, p, hp, hc⟩
  obtain ⟨N, bound⟩ := window_margin (h := H) H_west
    (fun i _ => H_zero i) p (2*T+1) hp
  let j := N + 1
  have large : j < 2^j := Nat.lt_two_pow_self
  let a := 2^j - 1 + T
  let b := 2^(j+1) - 1
  have pos := Nat.two_pow_pos j
  have old : N ≤ a := by dsimp [a,j] at *; omega
  have east : Carpet.Window H 1 a b p := by
    intro t lo hi
    apply east_window hc (j := j) <;> dsimp [a,b] at * <;> omega
  have centre : Carpet.Window H 0 a b p := fun t lo _ => hc t (by dsimp [a] at lo; omega)
  have contradiction := bound a b old east centre
  dsimp [a,b] at contradiction
  rw [Nat.pow_succ] at contradiction
  omega

end DrivenWindow
