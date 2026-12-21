module

public import Speed
public import Ruliology.CellularAutomata.Rule30WallPotential

/-!
# Optional cross-check with the first revision of Rule30PrizeKit PR 774

This file uses the ten Sharp witnesses in Harry Wade's commit 8ceea82.
They were subsequently taken out of the kit proposal. The general
shortest-prefix proof does not import them or rely on this file.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30SharpPrefix
open Rule30WallPotential.Refined

theorem transferred (m : Nat) : cost m ≤ (82*m+87)/13 := refined builds m

private theorem transfer {m n : Nat} (h : Sharp m n) (p : 2 ≤ m)
    (s : (82*m+87)/13 = n-2*(m-1)) : cost m = n-2*(m-1) := by
  have a := h.minimal builds_H
  have b := last_deadline p
  have c := transferred m
  omega

theorem ten :
    cost 7 = 50 ∧ cost 10 = 69 ∧ cost 12 = 82 ∧ cost 13 = 88 ∧ cost 14 = 95 ∧
    cost 16 = 107 ∧ cost 17 = 113 ∧ cost 18 = 120 ∧ cost 20 = 132 ∧ cost 30 = 195 := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := exactTimes
  exact ⟨transfer a (by decide) rfl,transfer b (by decide) rfl,transfer c (by decide) rfl,
    transfer d (by decide) rfl,transfer e (by decide) rfl,transfer f (by decide) rfl,
    transfer g (by decide) rfl,transfer h (by decide) rfl,transfer i (by decide) rfl,
    transfer j (by decide) rfl⟩

end Ruliology.CellularAutomata.Rule30SharpPrefix
