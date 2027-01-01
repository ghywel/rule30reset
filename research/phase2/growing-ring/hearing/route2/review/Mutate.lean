import Rows
import Held
open Ruliology.CellularAutomata.Rule30Fronts
/-- All trees with one leaf changed in direction. -/
def turnsOf : Tree → List Tree
  | .west n => [.east n]
  | .east n => [.west n]
  | .node a b => (turnsOf a).map (.node · b) ++ (turnsOf b).map (.node a ·)
def count (l : List Bool) : Nat × Nat := (l.length,(l.filter id).length)
-- one cell of the background changed: how many of the changed backgrounds pass
#eval settled.map fun w => count ((List.range w.size).map fun k => ({w with word := w.word ^^^ (1<<<k)}).sound)
-- one leaf turned round: how many of the changed tables pass
#eval settled.map fun w => count ((List.range w.table.length).flatMap fun k =>
  (turnsOf (w.table.getD k (.east 0))).map fun t => ({w with table := w.table.set k t}).sound)
-- the standing fronts: every other window in the same place
#eval count ((List.range (2^13)).map fun v => stands 7 13 17 8 67 v)
#eval count (((List.range 20).map fun k => stands 11 20 24 17 1766 (760771 ^^^ (1<<<k))))
#eval (stands 7 13 17 8 67 4337, stands 11 20 24 17 1766 760771, stands 7 13 17 8 67 4321)
