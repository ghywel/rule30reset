import Ruliology.CellularAutomata.Rule30Certificates.GateCover
/-! Controls for the table: the check refuses a wrong arrow, a lower rate and a root that is not the set of all rows. -/
open Ruliology.CellularAutomata.Rule30GateCover Ruliology.CellularAutomata.Rule30Certificates.GateCover

/-- State 0 passes with its own arrows, -/
example : good nodes states 24 3216 1371 1250 100000 0 = true := by decide +kernel
/-- its rows do go to the sets its arrows name, -/
example : first nodes 24 (root states 0) (rootAt states (white states 0)) (rootAt states (black states 0)) = true := by
  decide +kernel
/-- and not to the sets of some other states. -/
example : (List.range 40).any (fun j =>
    first nodes 24 (root states 0) (root states (j + 100)) (root states (j + 100))) = false := by decide +kernel
/-- At rate 109/100 the same weights do not pay. -/
example : block nodes states 24 3216 109 100 100000 7 0 = false := by decide +kernel
/-- State 1 is not the set of all rows. -/
example : root states 1 ≠ 1 := by decide +kernel
