import Ruliology.CellularAutomata.Rule30EffectiveCyclicStrips
import WordPeriod

/-! Simultaneous copies of one temporal word on opposite sides of the
ordinary singleton. The observers do not move during their windows. -/

namespace SeparatedCopies

open Ruliology.CellularAutomata
open Rule30Diagonals (D R R_periodic)
open Rule30Jen (cell)
open Rule30EffectiveCyclicStrips (wall reach threshold settled_by separated walls_before)

private theorem lift_period {f : Nat → Bool} {t0 d e : Nat}
    (per : ∀ t, t0 ≤ t → f (t+2^d) = f t) (le : d ≤ e) (n t : Nat) (old : t0 ≤ t) :
    f (t+n*2^e) = f t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.pow_add, Nat.mul_comm (2^d) (2^k), ← Nat.mul_assoc]
  exact Rule30LeftReset.periodic_iter per (n*2^k) t old

/-- A vertical word starting at moving western depth d, once its whole
western band has settled, can be copied both left and right at the same age. -/
theorem branch (a d m n : Nat) (inside : d ≤ a) (old : 2^(d+m) ≤ a) :
    let s := n*2^(2*a+d+m)
    ∀ u < m,
      cell (a+s+u) ((d:Int)-a-s) = cell (a+u) ((d:Int)-a) ∧
      cell (a+s+u) ((d:Int)-a+s) = cell (a+u) ((d:Int)-a) := by
  dsimp only
  intro u hu
  have settled : Rule30FrontLaw.frontBound (d+u) ≤ a+u := by
    have := Rule30FrontLaw.frontBound_le_two_pow (d+u)
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show d+u ≤ d+m by omega)
    omega
  have west := lift_period (Rule30FrontLaw.D_periodic_from_frontBound (d+u))
    (e := 2*a+d+m) (by omega) n (a+u) settled
  let z := 2*a+u-d
  have east := lift_period (f := R z) (t0 := 0) (fun t _ => R_periodic z t)
    (e := 2*a+d+m) (by dsimp [z]; omega) n (a+u) (by omega)
  unfold D at west
  unfold R at east
  let s := n*2^(2*a+d+m)
  change cell (a+u+s) ((d+u:Nat)-(a+u+s:Nat):Int) = cell (a+u) ((d+u:Nat)-(a+u:Nat):Int) at west
  change cell (a+u+s) ((a+u+s:Nat)-(z:Nat):Int) = cell (a+u) ((a+u:Nat)-(z:Nat):Int) at east
  change cell (a+s+u) ((d:Int)-a-s) = _ ∧ cell (a+s+u) ((d:Int)-a+s) = _
  rw [show a+s+u = a+u+s by omega]
  constructor
  · simpa only [show ((d+u:Nat)-(a+u+s:Nat):Int) = (d:Int)-a-s by omega,
      show ((d+u:Nat)-(a+u:Nat):Int) = (d:Int)-a by omega] using west
  · simpa only [show ((a+u+s:Nat)-(z:Nat):Int) = (d:Int)-a+s by dsimp [z]; omega,
      show ((a+u:Nat)-(z:Nat):Int) = (d:Int)-a by dsimp [z]; omega] using east

/-- On either of the first two columns behind an old western edge, each
ranked white/black pair contributes a separate change to the word. -/
theorem forced_changes (k m a d : Nat) (near : d ≤ 1)
    (size : reach (k+1)+3 ≤ m) (old : threshold (k+1) ≤ a) :
    ∃ v : Nat → Nat,
      (∀ i, i+1 < k → v i+2 < v (i+1)) ∧
      ∀ i < k, v i+2 < m ∧ cell (a+v i) ((d:Int)-a) = false ∧
        cell (a+(v i+2)) ((d:Int)-a) = true := by
  let v := fun i => wall (i+1)-d
  have above (i : Nat) : d ≤ wall (i+1) := by have := separated i; omega
  refine ⟨v, ?_, ?_⟩
  · intro i _
    have := separated (i+1)
    dsimp [v]; have := above i; omega
  · intro i hi
    have bound := walls_before (i+1) (k+1) (by omega)
    have one := (settled_by (i+1) (k+1) (by omega) (a+v i) (by omega)).1
    have two := (settled_by (i+1) (k+1) (by omega) (a+(v i+2)) (by omega)).2
    have atDepth := above i
    dsimp [v] at *
    unfold D at one two
    refine ⟨by omega, ?_, ?_⟩
    · rw [←one]; congr 1; omega
    · rw [←two]; congr 1; omega

/-- On the ordinary singleton there are matching fixed-column words of
arbitrarily large length and separation, with arbitrarily many changes
and no internal period up to any prescribed bound. The *same* word
works for every separation lower bound, and the sites straddle zero. -/
theorem arbitrarily_far_changing_copies (minLength changes periodBound : Nat) :
    ∃ m, minLength ≤ m ∧ ∃ word : Nat → Bool,
      (∀ p, 0 < p → p ≤ periodBound → ¬TracePairs.PeriodOn word m p) ∧
      (∃ v : Nat → Nat, (∀ i, i+1 < changes → v i+2 < v (i+1)) ∧
        ∀ i < changes, v i+2 < m ∧ word (v i) = false ∧ word (v i+2) = true) ∧
      ∀ gap : Nat, ∃ t : Nat, ∃ x y : Int, x < 0 ∧ 0 < y ∧ (gap : Int) ≤ y-x ∧
        ∀ u < m, cell (t+u) x = word u ∧ cell (t+u) y = word u := by
  let m := max (max minLength (reach (changes+1)+3)) (2*(periodBound*periodBound)+1)
  let a := max (2^(m+1)) (threshold (changes+1))
  have len : minLength ≤ m := by dsimp [m]; omega
  have walls : reach (changes+1)+3 ≤ m := by dsimp [m]; omega
  have age : threshold (changes+1) ≤ a := Nat.le_max_right ..
  obtain ⟨d, near, complex⟩ := TracePairs.edge_word_complex a m periodBound
    (by dsimp [m]; omega)
  have enough : 2^(d+m) ≤ a := Nat.le_trans
    (Nat.pow_le_pow_right (by decide) (by omega : d+m ≤ m+1)) (Nat.le_max_left ..)
  have inside : d ≤ a := by have := Nat.two_pow_pos (d+m); omega
  refine ⟨m, len, fun u => cell (a+u) ((d:Int)-a), complex,
    forced_changes changes m a d near walls age, ?_⟩
  intro gap
  let n := gap+a+1
  let s := n*2^(2*a+d+m)
  have far : n ≤ s := Nat.le_mul_of_pos_right n (Nat.two_pow_pos _)
  exact ⟨a+s, (d:Int)-a-s, (d:Int)-a+s,
    by dsimp [n] at far; omega, by dsimp [n] at far; omega,
    by dsimp [n] at far; omega, branch a d m n inside enough⟩

/-- On selected singleton windows the two distant columns act like neighbours.
At every black eastern tick, the western bit says exactly whether the eastern
bit will change next. There are as many distinct black opportunities as wanted. -/
theorem distant_neighbour_signal (minLength gap count : Nat) :
    ∃ m t : Nat, ∃ x y : Int, minLength ≤ m ∧ x < 0 ∧ 0 < y ∧ (gap:Int) ≤ y-x ∧
      (∀ u, u+1 < m → cell (t+u) y = true →
        cell (t+u+1) y = !(cell (t+u) x)) ∧
      ∃ v : Nat → Nat, (∀ i, i+1 < count → v i+2 < v (i+1)) ∧
        ∀ i < count, v i+3 < m ∧ cell (t+v i) y = false ∧ cell (t+(v i+2)) y = true := by
  let m := max minLength (reach (count+1)+4)
  let a := max (2^(1+m)) (threshold (count+1))
  let n := gap+a+1
  let s := n*2^(2*a+1+m)
  have old : 2^(1+m) ≤ a := Nat.le_max_left ..
  have positive : 1 ≤ a := Nat.le_trans (Nat.two_pow_pos _) old
  have baseOld : 2^(0+m) ≤ a := Nat.le_trans
    (Nat.pow_le_pow_right (by decide) (by omega : 0+m ≤ 1+m)) old
  have far : n ≤ s := Nat.le_mul_of_pos_right n (Nat.two_pow_pos _)
  have split : n*2^(2*a+1+m) = (n*2)*2^(2*a+0+m) := by
    rw [show 2*a+1+m = (2*a+0+m)+1 by omega, Nat.pow_succ, Nat.mul_comm (2^_) 2, Nat.mul_assoc]
  have left (u : Nat) (hu : u<m) :
      cell (a+s+u) (-(a:Int)-s) = cell (a+u) (-(a:Int)) := by
    have eq := (branch a 0 m (n*2) (by omega) baseOld u hu).1
    rw [show s = (n*2)*2^(2*a+0+m) from split]
    simpa only [Int.natCast_zero, Int.zero_sub] using eq
  have right (u : Nat) (hu : u<m) :
      cell (a+s+u) (1-(a:Int)+s) = cell (a+u) (1-(a:Int)) := by
    exact (branch a 1 m n positive old u hu).2
  refine ⟨m, a+s, -(a:Int)-s, 1-(a:Int)+s, Nat.le_max_left ..,
    by dsimp [n] at far; omega, by dsimp [n] at far; omega,
    by dsimp [n] at far; omega, ?_, ?_⟩
  · intro u hu black
    rw [right _ (by omega)] at black
    rw [show a+s+u+1 = a+s+(u+1) by omega, right _ hu, left _ (by omega)]
    rw [show a+(u+1) = (a+u)+1 by omega, Rule30Jen.cell, Rule30Jen.rule, black]
    simp [show 1-(a:Int)-1 = -a by omega]
  · have size : reach (count+1)+3 ≤ m-1 := by dsimp [m]; omega
    obtain ⟨v, sep, vals⟩ := forced_changes count (m-1) a 1 (by decide) size (Nat.le_max_right ..)
    refine ⟨v, sep, ?_⟩
    intro i hi
    have ⟨room,w,b⟩ := vals i hi
    exact ⟨by omega, (right _ (by omega)).trans w, (right _ (by omega)).trans b⟩

end SeparatedCopies
