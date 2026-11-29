import TightDoubletDeadline
import FourWordWindow

/-! Temporal two-letter words in one column of each six-site band. -/
namespace PhaseTwo.SixColumnWords

open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open PhaseTwo.DoubletBand PhaseTwo.RepeatBand PhaseTwo.FourWordWindow

theorem all_four_in_six {x : Int → Bool} {lo : Int} (black : x lo=true)
    (white : ∀ j : Int, j<lo → x j=false) (i : Int) :
    ∃ j : Fin 6, ∀ a b, CofinalPair (evol x) (i+j.val) a b :=
  DoubletBand.all_four_in_six black white i

def deadline (i : Int) (T : Nat) := whiteEnd i (tightDeadline i (whiteEnd i T))

/-- The same finite observation works for arbitrary eastern data. Only the
band's displacement from the initial leftmost black cell enters the bound. -/
theorem all_four_by_left_edge {x : Int → Bool} {lo : Int} (black : x lo=true)
    (white : ∀ j : Int, j<lo → x j=false) (i : Int) (T : Nat) :
    ∃ j : Fin 6, ∀ a b : Bool, ∃ t, T≤t ∧ t<deadline (i-lo) T ∧
      evol x t (i+j.val)=a ∧ evol x (t+1) (i+j.val)=b :=
  bracket_six_left_edge black white i T _ (both_colours_before_left_edge black white i (whiteEnd (i-lo) T))

/-- All four words finish by a common finite cutoff. Within this window
the same site witnesses each word. It can vary between windows. -/
theorem all_four_by (i : Int) (T : Nat) : ∃ j : Fin 6, ∀ a b : Bool, ∃ t,
    T≤t ∧ t<deadline i T ∧ cell t (i+j.val)=a ∧ cell (t+1) (i+j.val)=b :=
  bracket_six i T _ (both_colours_before_tight i (whiteEnd i T))

theorem both_repeats_near_centre (T : Nat) : ∃ j : Fin 6, ∀ b : Bool, ∃ t,
    T≤t ∧ t≤2*T+30 ∧ cell t j.val=b ∧ cell (t+1) j.val=b := by
  simpa [tightDeadline,Nat.mul_add,Nat.lt_succ_iff,Nat.add_assoc] using both_colours_before_tight 0 T

theorem all_four_near_centre (T : Nat) (positive : 1≤T) : ∃ j : Fin 6, ∀ a b : Bool, ∃ t,
    T≤t ∧ t<8*T+87 ∧ cell t j.val=a ∧ cell (t+1) j.val=b := by
  have bound : deadline 0 T = 8*T+87 := by
    simp [deadline,whiteEnd,tightDeadline, Nat.max_eq_left positive]
    omega
  simpa [bound] using all_four_by 0 T

end PhaseTwo.SixColumnWords
