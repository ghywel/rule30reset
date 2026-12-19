module
public import EastSearch

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30DiagonalReversal.EastSearch

private theorem two (C W : Nat → Bool) :
    (!(possible 2 C W false && possible 2 C W true)) =
      ((!C 1 && (W 1 ^^ C 2)) || (!C 0 && (W 0 ^^ C 1))) := by
  simp only [possible,Nat.any_succ,Nat.any_zero,scan]
  cases a : C 0 <;> cases b : C 1 <;> cases c : C 2 <;> cases d : W 0 <;>
    cases e : W 1 <;> decide

theorem determined_two_iff {x : Nat → Int → Bool} (hx : Orbit x) (v : Nat) :
    Determined 2 x v ↔ 2 ≤ v ∧ x v 0 = false ∧
      ((x (v-1) 0 = false ∧ x (v-1) (-1) = true) ∨
       (x (v-2) 0 = false ∧ (x (v-2) (-1) ^^ x (v-1) 0) = true)) := by
  rw [←flag_iff_determined hx]
  unfold flag
  simp only [two]
  by_cases hv : 2 ≤ v
  · simp [hv, show v-2+2=v by omega,show v-2+1=v-1 by omega]
    cases x v 0 <;> simp
  simp [hv]

end Ruliology.CellularAutomata.Rule30DiagonalReversal.EastSearch
