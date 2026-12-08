import FlipRecord
import Ruliology.CellularAutomata.Rule30HealingBound

/-! The westward record of one flipped cell never passes the kit's
recruitment frontier (`Rule30HealingBound`). The frontier reads one cell a
tick and climbs a diagonal on each black read, so a record of depth j by
tick L permits at most L − j black reads among the first L. -/
namespace HealingRecord

open Ruliology.CellularAutomata
open Rule30Realization (evol)
open FlipRecord (Row flip reached)
open Rule30HealingBound (IsR30Z K recruitCount front_ge front_pos_nonincreasing
  K_eq_sub_one_add_recruitCount)

theorem evol_isR30 (x : Row) : IsR30Z (evol x) := by
  intro t p
  rfl

theorem start_agree (x : Row) : ∀ p : Int, p ≤ -1 → evol (flip x 0) 0 p = evol x 0 p := by
  intro p hp
  show flip x 0 p = x p
  simp [FlipRecord.flip, show p ≠ 0 by omega]

/-- The frontier's spatial position never moves east. -/
theorem front_mono (E : Nat → Int → Bool) {s : Nat} :
    ∀ L : Nat, s ≤ L → K E L - (L : Int) ≤ K E s - (s : Int)
  | 0, h => by
    have : s = 0 := by omega
    subst this
    exact Int.le_refl _
  | L + 1, h => by
    by_cases hs : s = L + 1
    · subst hs
      exact Int.le_refl _
    · have ih := front_mono E (s := s) L (by omega)
      have step := front_pos_nonincreasing E L
      omega

/-- **Record below the frontier.** If one flip at the origin has been seen
at or west of −j by tick L, then j plus the number of black cells read by
the background's recruitment frontier in its first L ticks is at most L. -/
theorem record_le_frontier (x : Row) (L j : Nat) (h : reached x L j) :
    j + recruitCount (evol x) L ≤ L := by
  obtain ⟨t, ht, p, hp, ne⟩ := h
  have hf := front_ge (evol_isR30 x) (evol_isR30 (flip x 0)) (start_agree x) t p ne
  have hm := front_mono (evol x) L ht
  have hk := K_eq_sub_one_add_recruitCount (evol x) L
  omega

/-- The same frontier caps every eastern half-line change, not only one flip:
a difference seen at site p by tick L satisfies −p + B ≤ L. -/
theorem halfline_le_frontier (x y : Row) (agree : ∀ p : Int, p ≤ -1 → y p = x p)
    (L t : Nat) (ht : t ≤ L) (p : Int) (ne : evol y t p ≠ evol x t p) :
    -p + (recruitCount (evol x) L : Int) ≤ (L : Int) := by
  have hf := front_ge (evol_isR30 x) (evol_isR30 y) (by intro q hq; exact agree q hq) t p ne
  have hm := front_mono (evol x) L ht
  have hk := K_eq_sub_one_add_recruitCount (evol x) L
  omega

end HealingRecord
