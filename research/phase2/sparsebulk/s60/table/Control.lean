import Ruliology.CellularAutomata.Rule30Certificates.GateCover
/-! Controls for the table: the check refuses a wrong arrow, a lower rate and a root that is not the set of all rows. -/
open Ruliology.CellularAutomata.Rule30GateCover Ruliology.CellularAutomata.Rule30Certificates.GateCover

/-- State 0 passes with its own arrows, -/
example : good nodes states 23 1198 11 10 1048576 0 = true := by decide +kernel
/-- its rows do go to the sets its arrows name, -/
example : first nodes 23 (root states 0) (rootAt states (white states 0)) (rootAt states (black states 0)) = true := by
  decide +kernel
/-- and not to the sets of some other states. -/
example : (List.range 40).any (fun j =>
    first nodes 23 (root states 0) (root states (j + 100)) (root states (j + 100))) = false := by decide +kernel
/-- At rate 109/100 the same weights do not pay. -/
example : block nodes states 23 1198 109 100 1048576 7 0 = false := by decide +kernel
/-- State 1 is not the set of all rows. -/
example : root states 1 ≠ 1 := by decide +kernel
