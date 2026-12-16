import Decode

namespace OnePhase
open Ruliology.CellularAutomata Rule30Jen Rule30Ether
open Rule30AlternatingArrivals Rule30AlternatingArrivalsTables Rule30UniformEntry SecondReading

def bitAt (T t : Nat) : Nat :=
  (xor (binaryDigit 0 t) (decide (T%2=1))).toNat

theorem phase_bit {T t : Nat} (p : 0 < t)
    (clk : cell t 0 = decide (t%2=T%2)) : bitAt T t = runLen t 0 % 2 := by
  unfold bitAt
  rw [binaryDigit_eq (by omega) (by omega)]
  unfold binaryReading eastDepthOdd
  rw [clk]
  cases a : decide (t%2=T%2) <;> cases b : decide (T%2=1) <;>
    cases c : decide (((t:Int) - 0 - 1 - runLen t 0) % 2 = 1) <;>
      simp at a b c ⊢ <;> omega

def hits (T k : Nat) := bitAt T (W T k) + bitAt T (W T k+1)

theorem split_pair {T : Nat} (h : AltCenter T) (k : Nat) (hk : 35 ≤ k) :
    hits T k + (gate trueRight T k).toNat = 1 := by
  have a : cell (W T k) 0 = decide (W T k%2 = T%2) := by
    rw [(show cell (W T k) 0 = false from (h k).2),decide_eq_false (by unfold W; omega)]
  have b : cell (W T k+1) 0 = decide ((W T k+1)%2=T%2) := by
    rw [decide_eq_true (by unfold W; omega), show W T k+1=T+2*(k+1) by unfold W; omega]
    exact (h (k+1)).1
  unfold hits
  rw [phase_bit (by unfold W; omega) a,phase_bit (by omega) b,gate_bit]
  have z := sum_one h hk
  by_cases e : row T k%2=1 <;> simp [e] <;> omega

theorem two {T : Nat} (h : AltCenter T) (k : Nat) (hk : 35 ≤ k) :
    1 ≤ hits T k + hits T (k+1) := by
  have a := split_pair h k hk
  have b := split_pair h (k+1) (by omega)
  cases g : gate trueRight T k
  · rw [g] at a; simp at a; omega
  · rw [(law_of_alt trueRight_isR30 h.alt).lone k g] at b; simp at b; omega

theorem five {T : Nat} (h : AltCenter T) (k : Nat) (hk : 35 ≤ k) :
    hits T k + hits T (k+1) + hits T (k+2) + hits T (k+3) + hits T (k+4) ≤ 4 := by
  have a (i) : hits T (k+i) ≤ 1 := by have := split_pair h (k+i) (by omega); omega
  have a0 := a 0; have a1 := a 1; have a2 := a 2; have a3 := a 3; have a4 := a 4
  rw [Nat.add_zero] at a0
  apply Classical.byContradiction
  intro too
  apply clean_of_set trueRight_isR30 h.alt (uniform_entry trueRight_isR30 h.alt hk)
    [false,false,false,false,false] (by decide) 0
  intro i hi
  change i < 5 at hi
  rw [Nat.zero_add]
  have bound : hits T (k+i) = 1 := by
    have z : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases z with rfl|rfl|rfl|rfl|rfl <;> try rw [Nat.add_zero]
    all_goals omega
  have b := split_pair h (k+i) (by omega)
  have d : [false,false,false,false,false].getD i false = false :=
    (by decide : ∀ j : Fin 5, [false,false,false,false,false].getD j.val false = false) ⟨i,hi⟩
  rw [d]
  cases g : gate trueRight T (k+i)
  · exact g
  · rw [g,bound] at b; contradiction

/-- Count the ordinary bits starting on white, complementing for black-on-odd. -/
def twenty (T k : Nat) :=
  hits T k + hits T (k+1) + hits T (k+2) + hits T (k+3) + hits T (k+4) +
  hits T (k+5) + hits T (k+6) + hits T (k+7) + hits T (k+8) + hits T (k+9)

theorem bias {T : Nat} (h : AltCenter T) (k : Nat) (hk : 35 ≤ k) :
    5 ≤ twenty T k ∧ twenty T k ≤ 8 := by
  have a := two h k hk
  have b := two h (k+2) (by omega)
  have c := two h (k+4) (by omega)
  have d := two h (k+6) (by omega)
  have e := two h (k+8) (by omega)
  have f := five h k hk
  have g := five h (k+5) (by omega)
  unfold twenty
  simp only [Nat.add_assoc,Nat.reduceAdd] at b c d e g
  omega

end OnePhase
