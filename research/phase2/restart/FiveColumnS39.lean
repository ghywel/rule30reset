import FiveColumnWords
import AlternatingFlanks

/-! S39's recurrence and finite windows at width five. The original six-site
finite bounds remain available in SixColumnWords. -/
namespace PhaseTwo.FiveColumnS39

open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open PhaseTwo.RepeatBand PhaseTwo.FiveColumn PhaseTwo.FourWordWindow

theorem all_four_in_five {x : Int → Bool} {lo : Int} (black : x lo=true)
    (white : ∀ j : Int, j<lo → x j=false) (i : Int) :
    ∃ j : Fin 5, ∀ a b, CofinalPair (evol x) (i+j.val) a b :=
  recurrence_of_check black white i

theorem both_break_depths_in_five (i : Int) : ∃ j : Fin 5,
    CofinalPair cell (i+j.val) true true ∧
    CofinalTriple cell (i+j.val) true false false := by
  obtain ⟨j,h⟩ := all_four_in_five (x:=seed) (lo:=0) rfl
    (fun p hp => by simp [seed]; omega) i
  have hs (a b : Bool) : CofinalPair cell (i+j.val) a b := by
    simpa only [CofinalPair,evol_seed] using h a b
  exact ⟨j,hs true true,(run_ends_of_doubles (fun b => hs b b) false).1⟩

def deadline (i : Int) (T : Nat) := whiteEnd i (repeatEnd i (whiteEnd i T))

theorem all_four_by_left_edge {x : Int → Bool} {lo : Int} (black : x lo=true)
    (white : ∀ j : Int, j<lo → x j=false) (i : Int) (T : Nat) :
    ∃ j : Fin 5, ∀ a b : Bool, ∃ t, T≤t ∧ t<deadline (i-lo) T ∧
      evol x t (i+j.val)=a ∧ evol x (t+1) (i+j.val)=b :=
  bracket_left_edge (by decide) black white i T _
    (both_repeats_of_check black white i (whiteEnd (i-lo) T))

private theorem repeatEnd_zero (T : Nat) : repeatEnd 0 T = 8*T+954 := by
  simp [repeatEnd,exceptionalEnd,DoubletBand.tightDeadline]
  omega

theorem both_repeats_near_centre (T : Nat) : ∃ j : Fin 5, ∀ b : Bool, ∃ t,
    T≤t ∧ t≤8*T+953 ∧ cell t j.val=b ∧ cell (t+1) j.val=b := by
  simpa [repeatEnd_zero, evol_seed, Nat.lt_succ_iff, Nat.add_assoc] using
    both_repeats_of_check (x:=seed) (lo:=0) rfl
      (fun p hp => by simp [seed]; omega) 0 T

theorem all_four_near_centre (T : Nat) (positive : 1≤T) : ∃ j : Fin 5, ∀ a b : Bool, ∃ t,
    T≤t ∧ t<32*T+1993 ∧ cell t j.val=a ∧ cell (t+1) j.val=b := by
  have bound : deadline 0 T = 32*T+1993 := by
    simp [deadline,repeatEnd_zero, whiteEnd]
    omega
  simpa [bound,evol_seed] using all_four_by_left_edge (x:=seed) (lo:=0) rfl
    (fun p hp => by simp [seed]; omega) 0 T

theorem all_pairs_on_flanks {T : Nat} (clock : AlternatingFlanks.Clock T) :
    (∀ a b, CofinalPair cell (-3) a b) ∧ (∀ a b, CofinalPair cell (-2) a b) ∧
      (∀ a b, CofinalPair cell 1 a b) :=
  AlternatingFlanks.all_pairs_on_flanks clock

theorem no_period_two_of_east_split (p : Fin 2)
    (split : ∀ b : Bool, ∀ B, ∃ t, B≤t ∧ t%2=p.val ∧ cell t 1=true ∧ cell (t+1) 1=b) :
    ¬∃ T, ∀ t, T≤t → cell (t+2) 0=cell t 0 :=
  AlternatingFlanks.no_period_two_of_east_split p split

end PhaseTwo.FiveColumnS39
