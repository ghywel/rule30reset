import DamageReadout
import BoundedOrbit

namespace PrizeHeight
open Ruliology.CellularAutomata Rule30Jen

/-- A single finite physical flip and the ordinary signed Mahler recurrence
at its centre: an infinite bounded numerator orbit is exactly a prize failure. -/
theorem problem1_iff_no_bounded_grid :
    Rule30Prize.Problem1 ↔ ¬ ∃ d m, MahlerBoundedOrbit.Orbit (fun t => DamageReadout.west t 0) m d := by
  rw [MahlerBoundedOrbit.bounded_orbit_iff]
  exact not_congr (DamageReadout.periodic_iff_damage 0)

end PrizeHeight
