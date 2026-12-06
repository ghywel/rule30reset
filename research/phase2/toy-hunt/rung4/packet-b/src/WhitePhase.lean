import WindowMargin

namespace DrivenWindow

open Ruliology.CellularAutomata.Rule30Jen (cell)

/-- In ordinary Rule 30, if the centre is periodic on a sufficiently late,
near-doubling window, its eastern neighbour breaks that period at a white
phase within the same window. This only assumes local centre periodicity. -/
theorem free_white_phase_break (p M a b : Nat) (hp : 0 < p)
    (old : margin_deadline p M ≤ a) (long : 2*a ≤ b+M)
    (centre : Carpet.Window cell 0 a b p) :
    ∃ t, a ≤ t ∧ t+p < b ∧ cell t 0 = false ∧ cell (t+p) 1 ≠ cell t 1 := by
  apply Classical.byContradiction
  intro none
  have masked (t : Nat) (lo : a ≤ t) (hi : t+p < b) :
      (cell (t+p) 0 || cell (t+p) 1) = (cell t 0 || cell t 1) := by
    rw [centre t lo hi]
    cases c : cell t 0 with
    | true => rfl
    | false =>
      have agree : cell (t+p) 1 = cell t 1 := Classical.byContradiction
        (fun differ => none ⟨t, lo, hi, c, differ⟩)
      rw [agree]
  have := free_masked_margin p M hp a b old centre masked
  omega

end DrivenWindow
