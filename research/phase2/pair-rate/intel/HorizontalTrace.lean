import WesternFibre

/-! With the center trace fixed, the length-L initial western segment and the
length-L adjacent western trace make exactly the same partition of seed rows. -/
namespace HorizontalTrace
open FlipRecord (Row pairWord)
open Ruliology.CellularAutomata.Rule30Realization (evol)

theorem same_west_iff {x y : Row} (L : Nat)
    (centre : ∀ t < L, evol x t 0 = evol y t 0) :
    (∀ p : Int, -(L:Int) ≤ p → p < 0 → x p = y p) ↔
      (∀ t < L, evol x t (-1) = evol y t (-1)) := by
  constructor
  · intro west
    have triangle (t : Nat) (ht : t<L) (p : Int) (lo : -(L:Int)+t ≤ p) (hi : p≤0) :
        evol x t p = evol y t p := by
      by_cases zero : p=0
      · subst p; exact centre t (by omega)
      induction t generalizing p with
      | zero => exact west p (by omega) (by omega)
      | succ t ih =>
        have east : evol x t (p+1) = evol y t (p+1) := by
          by_cases atWall : p+1=0
          · rw [atWall]; exact centre t (by omega)
          · exact ih (by omega) _ (by omega) (by omega) atWall
        simp only [evol,ih (by omega) (p-1) (by omega) (by omega) (by omega),
          ih (by omega) p (by omega) hi zero,east]
    intro t ht
    exact triangle t ht (-1) (by omega) (by decide)
  · intro near p lo hi
    cases L with
    | zero => omega
    | succ k =>
      have pair : pairWord x k = pairWord y k := by
        funext t
        have ht := t.isLt
        exact Prod.ext (near t.val ht) (centre t.val (by omega))
      exact WesternFibre.seed_agrees pair p (by omega) (by omega)

end HorizontalTrace
