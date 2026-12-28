module
public import Ruliology.CellularAutomata.Rule30Strikes

/-! Rule 30 joins an adjacent pair of parent runs exactly at a `01001` word. -/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30StrikeRunParents

open Rule30Realization (evol)
open Rule30Jen (rule)
open Rule30Strikes (below_black)

private theorem child (x : Int → Bool) (t : Nat) (z : Int) :
    evol x (t + 1) z = rule (evol x t (z - 1)) (evol x t z) (evol x t (z + 1)) := rfl

/-- The left endpoints of consecutive old runs whose downward outlets lie in the
same run of the next row. -/
def AdjacentParents (x : Int → Bool) (t : Nat) (i j : Int) : Prop :=
  i < j ∧ evol x t (i - 1) = false ∧ evol x t i = true ∧
    evol x t (j - 1) = false ∧ evol x t j = true ∧
    (∀ z, i < z → z < j → ¬(evol x t (z - 1) = false ∧ evol x t z = true)) ∧
    (∀ z, i ≤ z → z ≤ j → evol x (t + 1) z = true)

/-- Consecutive parents of one run join across exactly two whites, with the western
parent a singleton. The word `01001` specifies one such pair, including its positions. -/
theorem adjacent_parents_iff (x : Int → Bool) (t : Nat) (i j : Int) :
    AdjacentParents x t i j ↔
      j = i + 3 ∧ evol x t (i - 1) = false ∧ evol x t i = true ∧
      evol x t (i + 1) = false ∧ evol x t (i + 2) = false ∧ evol x t (i + 3) = true := by
  constructor
  · rintro ⟨lt, wi, bi, wj, bj, noRun, joined⟩
    have gap (z : Int) (hz : i < z) (hz' : z < j) : evol x t z = false := by
      cases bz : evol x t z with
      | false => rfl
      | true =>
        have down := joined z (by omega) (by omega)
        rw [below_black bz] at down
        have white : evol x t (z - 1) = false := by
          cases c : evol x t (z - 1)
          · rfl
          · rw [c] at down; contradiction
        exact False.elim (noRun z hz hz' ⟨white,bz⟩)
    have sep : i + 2 ≤ j := by
      apply Classical.byContradiction
      intro h
      have e : j - 1 = i := by omega
      rw [e, bi] at wj
      contradiction
    have w1 := gap (i+1) (by omega) (by omega)
    have sep' : i + 3 ≤ j := by
      apply Classical.byContradiction
      intro h
      have j2 : j = i + 2 := by omega
      have dark := joined (i+1) (by omega) (by omega)
      rw [child, show i + 1 - 1 = i by omega, bi, w1, show i+1+1 = j by omega, bj] at dark
      contradiction
    have w2 := gap (i+2) (by omega) (by omega)
    have eq : j = i + 3 := by
      apply Classical.byContradiction
      intro h
      have w3 := gap (i+3) (by omega) (by omega)
      have dark := joined (i+2) (by omega) (by omega)
      rw [child, show i + 2 - 1 = i + 1 by omega, w1, w2, show i+2+1 = i+3 by omega, w3] at dark
      contradiction
    exact ⟨eq,wi,bi,w1,w2,by simpa only [eq] using bj⟩
  · rintro ⟨rfl, w0, b1, w1, w2, b2⟩
    refine ⟨by omega,w0,b1,by simpa only [show i+3-1=i+2 by omega] using w2,b2,?_,?_⟩
    · intro z l r
      have e : z = i+1 ∨ z = i+2 := by omega
      rcases e with rfl | rfl
      · simp [w1]
      · simp [w2]
    · intro z l r
      have e : z = i ∨ z = i+1 ∨ z = i+2 ∨ z = i+3 := by omega
      rcases e with rfl | rfl | rfl | rfl
      · rw [below_black b1, w0]; rfl
      · rw [child, show i+1-1=i by omega, show i+1+1=i+2 by omega, b1,w1,w2]; rfl
      · rw [child, show i+2-1=i+1 by omega, show i+2+1=i+3 by omega, w1,w2,b2]; rfl
      · rw [below_black b2, show i+3-1=i+2 by omega, w2]; rfl

/-- Count one birth for each child with no parent and one merger for each parent
beyond the first. The identity applies to a single cluster by taking just its child runs. -/
theorem run_count_balance (parents : List Nat) :
    parents.length + (parents.map (· - 1)).sum =
      parents.sum + (parents.map (fun n => if n = 0 then 1 else 0)).sum := by
  induction parents with
  | nil => rfl
  | cons k rest ih =>
    cases k <;> simp at ih ⊢ <;> omega

end Ruliology.CellularAutomata.Rule30StrikeRunParents
