module
public import Doubles

/-!
# Witnesses for the two alternatives after six double lives
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EventWords
open Rule30Realization

/-- The first bit distinguishes a complete word (false) from an interior piece
(true). Both centre traces end with a death at 19 and an empty at 20. -/
def sixTrace (b : Bool) (k : Nat) : Bool :=
  if k = 0 then b else if k < 19 then doubleColour k else false

def westDates (x : History) :=
  (List.range 18).filterMap fun k =>
    if emptyAt x (k+1) (-1) then some (k+1) else none

private def right (bits : Nat) (i : Int) := bits.testBit (i-1).toNat

private def rebuilt (b : Bool) (bits : Nat) : History :=
  fun t p => if 1 ≤ p then rh (right bits) (sixTrace b) t p else
    lc (right bits) (sixTrace b) (-p).toNat t

private theorem example_row (b : Bool) (bits : Nat) (dates : List Nat)
    (h : westDates (rebuilt b bits) = dates) :
    ∃ x : History, Law x ∧ (∀ k, x k 0 = sixTrace b k) ∧ westDates x = dates := by
  refine ⟨evol (conf (right bits) (sixTrace b)),law_evol _,(realize _ _).2,?_⟩
  have t : evol (conf (right bits) (sixTrace b)) = rebuilt b bits :=
    funext fun t => funext fun p => evol_conf _ _ _ _
  rw [t,h]

/-- Either launch can be the only western empty event in the whole word.
Changing the leading 00 to 10 allows the west to stay active throughout. -/
theorem double_sharp :
    (∃ x : History, Law x ∧ (∀ k, x k 0 = sixTrace false k) ∧ westDates x = [13]) ∧
    (∃ x : History, Law x ∧ (∀ k, x k 0 = sixTrace false k) ∧ westDates x = [16]) ∧
    (∃ x : History, Law x ∧ (∀ k, x k 0 = sixTrace true k) ∧ westDates x = []) := by
  exact ⟨example_row false 16 _ (by decide +kernel),
         example_row false 112 _ (by decide +kernel),
         example_row true 59 _ (by decide +kernel)⟩

end Ruliology.CellularAutomata.Rule30EventWords
