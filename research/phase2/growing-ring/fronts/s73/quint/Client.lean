import Ruliology.CellularAutomata.Rule30CheckerboardDynamics

-- A client of the original module, with no direct import of the speed theorem.
open Ruliology.CellularAutomata.Rule30CheckerboardDynamics

#check stepConeBits
#check allBelowCD
#check checkMask3
#check twoStepNonLock
#check three_step_max_shift_forces_lock_and_two_step_counterexample
#check max_speed_orbit_forces_lock_all_t
#check zbl_max_speed_forces_zlock_all_t
#check right_defect_exact_velocity_backward_and_forward
#check finPert_unique_periodic_and_aperiodic_orbits

example (w : Nat) : stepConeBits w = w ^^^ ((w / 2) ||| (w / 4)) := rfl
example (n : Nat) (p : Nat → Bool) : allBelowCD (n+1) p = (p n && allBelowCD n p) := by
  rw [allBelowCD]
example : allBelowCD 32 checkMask3 = true := by decide +kernel
example : twoStepNonLock (-8) = true := by decide
