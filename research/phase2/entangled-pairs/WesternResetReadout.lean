import WhiteTicks

namespace WesternResetReadout
open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30Jen (rule)

/-- Two updates are a western copy with an eastern correction precisely
    when the old left and centre bits agree. -/
theorem two_tick (x : Int → Bool) (t : Nat) (p : Int) :
    evol x (t + 2) p = (evol x t (p - 2) ^^
      ((evol x t (p - 1) == evol x t p) && (evol x t (p + 1) || evol x t (p + 2)))) := by
  change rule
    (rule (evol x t (p - 1 - 1)) (evol x t (p - 1)) (evol x t (p - 1 + 1)))
    (rule (evol x t (p - 1)) (evol x t p) (evol x t (p + 1)))
    (rule (evol x t (p + 1 - 1)) (evol x t (p + 1)) (evol x t (p + 1 + 1))) = _
  rw [show p-1-1=p-2 by omega, show p-1+1=p by omega,
      show p+1-1=p by omega, show p+1+1=p+2 by omega]
  cases evol x t (p-2) <;> cases evol x t (p-1) <;> cases evol x t p <;>
    cases evol x t (p+1) <;> cases evol x t (p+2) <;> rfl

theorem two_tick_copy (x : Int → Bool) (t : Nat) (p : Int)
    (opposite : evol x t (p-1) ≠ evol x t p) :
    evol x (t+2) p = evol x t (p-2) := by
  rw [two_tick]
  cases hl : evol x t (p-1) <;> cases hc : evol x t p <;> simp_all

/-- An alternating band transports its guaranteed bits two places right
    every two ticks, for as many steps as the observed western band covers. -/
theorem alternating_strip (x : Int → Bool) (t : Nat) (l r : Int)
    (alternates : ∀ j : Int, l < j → j ≤ r → evol x t (j-1) ≠ evol x t j) :
    ∀ (k : Nat) (p : Int), l + 2*(k:Int) ≤ p → p ≤ r →
      evol x (t+2*k) p = evol x t (p-2*(k:Int)) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro p hp hr
    have differ : evol x (t+2*k) (p-1) ≠ evol x (t+2*k) p := by
      rw [ih (p-1) (by omega) (by omega), ih p (by omega) hr,
          show p-1-2*(k:Int)=p-2*(k:Int)-1 by omega]
      exact alternates _ (by omega) (by omega)
    rw [show t+2*(k+1)=t+2*k+2 by omega, two_tick_copy x _ _ differ,
        ih (p-2) (by omega) (by omega)]
    congr 1
    omega

private theorem equal_of_opposites (a b c : Bool) (ab : a ≠ b) (bc : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem even_side (x : Int → Bool) (t : Nat) (l : Int)
    (alternates : ∀ j : Int, l < j → j ≤ 0 → evol x t (j-1) ≠ evol x t j) :
    ∀ k : Nat, l ≤ -2*(k:Int) → evol x t (-2*(k:Int)) = evol x t 0 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro h
    refine Eq.trans ?_ (ih (by omega))
    apply equal_of_opposites _ (evol x t (-2*(k:Int)-1)) _
    · rw [show -2*(((k+1:Nat):Int))=-2*(k:Int)-1-1 by omega]
      exact alternates _ (by omega) (by omega)
    · exact alternates _ (by omega) (by omega)

/-- A one-sided checkerboard suffix ending in black makes the centre black
    through twice its half-width, for any eastern starting cells. -/
theorem alternating_black_run (x : Int → Bool) (t k : Nat)
    (startBlack : evol x t 0 = true)
    (alternates : ∀ j : Int, -2*(k:Int) < j → j ≤ 0 → evol x t (j-1) ≠ evol x t j) :
    ∀ u : Nat, u ≤ 2*k → evol x (t+u) 0 = true := by
  have even (j : Nat) (hj : j ≤ k) : evol x (t+2*j) 0 = true := by
    rw [alternating_strip x t (-2*(k:Int)) 0 alternates j 0 (by omega) (by omega)]
    rw [show (0:Int)-2*(j:Int)=-2*(j:Int) by omega, even_side x t _ alternates j (by omega), startBlack]
  intro u hu
  let j := u / 2
  by_cases parity : u % 2 = 0
  · rw [show u=2*j by dsimp [j]; omega]
    exact even j (by dsimp [j]; omega)
  · have hj : j < k := by dsimp [j]; omega
    have prev : evol x (t+2*j) (-1) = false := by
      rw [alternating_strip x t (-2*(k:Int)) 0 alternates j (-1) (by omega) (by omega)]
      have diff := alternates (-2*(j:Int)) (by omega) (by omega)
      have same := even_side x t _ alternates j (by omega)
      rw [same,startBlack] at diff
      rw [show (-1:Int)-2*(j:Int)=-2*(j:Int)-1 by omega]
      cases b : evol x t (-2*(j:Int)-1) <;> simp_all
    rw [show t+u=t+2*j+1 by dsimp [j]; omega]
    simp [evol, rule, even j (by omega), prev]

/-- The reset word 010 ending at the singleton centre at 339 gives
    the age-341 prediction before either later centre reading. -/
theorem white_two_tick_at_339 : evol WhiteTicks.singletonRow 341 0 = false := by
  obtain ⟨ll, left, mid⟩ := WhiteTicks.singleton_reset_339
  exact (two_tick_copy _ 339 0 (by simp [left, mid])).trans ll

/-- The same western observations have a predetermined second future
    colour and an ambiguous first one. -/
theorem different_one_same_two_at_348 :
    (∀ t ≤ 348, ∀ p : Int, p ≤ 0 →
      evol WhiteTicks.singletonRow t p = evol WhiteTicks.eastAlteration t p) ∧
    evol WhiteTicks.singletonRow 349 0 ≠ evol WhiteTicks.eastAlteration 349 0 ∧
    evol WhiteTicks.singletonRow 350 0 = true ∧ evol WhiteTicks.eastAlteration 350 0 = true := by
  obtain ⟨west, white, up, down⟩ := WhiteTicks.west_indistinguishable_348
  obtain ⟨left, ll⟩ := WhiteTicks.singleton_neighbours_348
  refine ⟨west, by simp [up, down], ?_, ?_⟩
  · rw [two_tick_copy _ 348 0 (by simp [left, white])]
    exact ll
  · have al : evol WhiteTicks.eastAlteration 348 (-1) = true :=
      (west 348 (by omega) (-1) (by omega)).symm.trans left
    have ac : evol WhiteTicks.eastAlteration 348 0 = false :=
      (west 348 (by omega) 0 (by omega)).symm.trans white
    have all : evol WhiteTicks.eastAlteration 348 (-2) = true := by
      rw [← west 348 (by omega) (-2) (by omega)]
      exact ll
    rw [two_tick_copy WhiteTicks.eastAlteration 348 0 (by simp [al, ac])]
    exact all

end WesternResetReadout
