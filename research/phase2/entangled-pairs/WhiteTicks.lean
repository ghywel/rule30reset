import Ruliology.CellularAutomata.Rule30Realization

/-!
One white-centre reading followed by the next centre colour reveals site +1
at the white tick if site -1 is known. A black value there gives another
known value one tick later. An observer at +2 can maintain the recovered
site +1 permanently.
-/
namespace WhiteTicks
open Ruliology.CellularAutomata.Rule30Realization (evol)

theorem centre_white (x : Int → Bool) (t : Nat) (h : evol x t 0 = false) :
    evol x (t+1) 0 = Bool.xor (evol x t (-1)) (evol x t 1) := by
  simp [evol, Ruliology.CellularAutomata.Rule30Jen.rule, h]

theorem reveal (x : Int → Bool) (t : Nat) (h : evol x t 0 = false) :
    evol x t 1 = Bool.xor (evol x t (-1)) (evol x (t+1) 0) := by
  rw [centre_white x t h]
  cases evol x t (-1) <;> cases evol x t 1 <;> rfl

theorem propagate_black_east (x : Int → Bool) (t : Nat) (east : evol x t 1 = true) :
    evol x (t+1) 1 = !(evol x t 0) := by
  simp [evol, Ruliology.CellularAutomata.Rule30Jen.rule, east]

theorem two_white_forecast (x : Int → Bool) (t : Nat) (a : evol x t 0 = false)
    (b : evol x (t+1) 0 = false) (l : evol x t (-1) = true) :
    evol x (t+2) 0 = !(evol x (t+1) (-1)) := by
  have e : evol x t 1 = true := by simpa [b,l] using reveal x t a
  have e' : evol x (t+1) 1 = true := by simpa [a] using propagate_black_east x t e
  simp [show t+2=t+1+1 by omega, centre_white x (t+1) b, e']

/-- At a white tick, the next centre differs between two histories precisely
    when site +1 differs, given agreement at site -1. -/
theorem next_agrees_iff (x y : Int → Bool) (t : Nat)
    (a : evol x t 0 = false) (b : evol y t 0 = false)
    (l : evol x t (-1) = evol y t (-1)) :
    evol x (t+1) 0 = evol y (t+1) 0 ↔ evol x t 1 = evol y t 1 := by
  rw [centre_white x t a, centre_white y t b, l]
  cases evol y t (-1) <;> cases evol x t 1 <;> cases evol y t 1 <;> decide

/-- Once one white tick reveals +1, the traces at 0 and +2 transport
    that agreement forward. Agreement at -1 is needed only to start this. -/
theorem plus_two_tracks (x y : Int → Bool) (s : Nat) (white : evol x s 0 = false)
    (west : evol x s (-1) = evol y s (-1)) (n : Nat) (nextAvailable : 0 < n)
    (centre : ∀ t ≤ n, evol x (s+t) 0 = evol y (s+t) 0)
    (east : ∀ t < n, evol x (s+t) 2 = evol y (s+t) 2) :
    evol x (s+n) 1 = evol y (s+n) 1 := by
  have c0 : evol x s 0 = evol y s 0 := by simpa using centre 0 (by omega)
  have init := (next_agrees_iff x y s white (c0 ▸ white) west).mp (centre 1 (by omega))
  have rec_eq : ∀ t ≤ n, evol x (s+t) 1 = evol y (s+t) 1 := by
    intro t
    induction t with
    | zero => simpa using init
    | succ t ih =>
      intro ht
      rw [show s+(t+1)=s+t+1 by omega, evol, evol]
      change Ruliology.CellularAutomata.Rule30Jen.rule
          (evol x (s+t) 0) (evol x (s+t) 1) (evol x (s+t) 2) =
        Ruliology.CellularAutomata.Rule30Jen.rule
          (evol y (s+t) 0) (evol y (s+t) 1) (evol y (s+t) 2)
      rw [centre t (by omega), ih (by omega), east t (by omega)]
  exact rec_eq n (Nat.le_refl _)

private def rowOf (mask : Nat) (p : Int) : Bool :=
  if p < 0 then false else mask.testBit p.toNat

private def diagonalStep (m : Nat) : Nat := (m <<< 2) ^^^ ((m <<< 1) ||| m)

private theorem diagonalStep_spec (m : Nat) (p : Int) :
    rowOf (diagonalStep m) (p+1) =
      Ruliology.CellularAutomata.Rule30Jen.rule (rowOf m (p-1)) (rowOf m p) (rowOf m (p+1)) := by
  by_cases hh : p < -1
  · simp [rowOf, Ruliology.CellularAutomata.Rule30Jen.rule, show p+1<0 by omega, show p-1<0 by omega,
      show p<0 by omega]
  by_cases hm : p = -1
  · subst p
    simp [rowOf, diagonalStep, Ruliology.CellularAutomata.Rule30Jen.rule]
  by_cases hz : p = 0
  · subst p
    simp [rowOf, diagonalStep, Ruliology.CellularAutomata.Rule30Jen.rule, Nat.testBit_xor,
      Nat.testBit_or, Nat.testBit_shiftLeft]
  have h0 : ¬ p < 0 := by omega
  have h1 : ¬ p+1 < 0 := by omega
  have h2 : ¬ p-1 < 0 := by omega
  simp [rowOf, h0, h1, h2, diagonalStep, Ruliology.CellularAutomata.Rule30Jen.rule,
    Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft,
    show 2 ≤ (p+1).toNat by omega,
    show 1 ≤ (p+1).toNat by omega,
    show (p+1).toNat-2=(p-1).toNat by omega, show (p+1).toNat-1=p.toNat by omega]

private def run (m : Nat) : Nat → Nat
  | 0 => m
  | t+1 => diagonalStep (run m t)

private theorem run_spec (m t : Nat) (p : Int) :
    evol (rowOf m) t p = rowOf (run m t) (p+t) := by
  induction t generalizing p with
  | zero => simp [evol, run]
  | succ t ih =>
    rw [evol, ih, ih, ih, run]
    rw [show p-1+(t:Int)=p+t-1 by omega, show p+1+(t:Int)=p+t+1 by omega,
      show p+((t+1:Nat):Int)=p+t+1 by omega]
    exact (diagonalStep_spec (run m t) (p+t)).symm

private def matchPrefix : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | n+1, t, a, b => (a.testBit t == b.testBit t) &&
      matchPrefix n (t+1) (diagonalStep a) (diagonalStep b)

private theorem prefix_at (n t a b : Nat) (h : matchPrefix n t a b = true) :
    ∀ k < n, (run a k).testBit (t+k) = (run b k).testBit (t+k) := by
  induction n generalizing t a b with
  | zero => omega
  | succ n ih =>
    simp only [matchPrefix, Bool.and_eq_true, beq_iff_eq] at h
    intro k hk
    cases k with
    | zero => simpa [run] using h.1
    | succ j =>
      have move (v : Nat) : ∀ i, run v (i+1) = run (diagonalStep v) i := by
        intro i
        induction i with
        | zero => rfl
        | succ i hi =>
          change diagonalStep (run v (i+1)) = diagonalStep (run (diagonalStep v) i)
          rw [hi]
      rw [move, move, show t+(j+1)=t+1+j by omega]
      exact ih _ _ _ h.2 j (by omega)

def singletonRow : Int → Bool := rowOf 1
def eastAlteration : Int → Bool := rowOf (1 ||| (1 <<< 120))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- The true singleton and a seed with one additional black at +120 agree
    everywhere at and west of zero through 348 and give opposite answers at 349. -/
theorem west_indistinguishable_348 :
    (∀ t ≤ 348, ∀ p : Int, p ≤ 0 → evol singletonRow t p = evol eastAlteration t p) ∧
    evol singletonRow 348 0 = false ∧ evol singletonRow 349 0 = true ∧
    evol eastAlteration 349 0 = false := by
  have words : matchPrefix 349 0 1 (1 ||| (1 <<< 120)) = true := by decide
  have centre (t : Nat) (ht : t ≤ 348) :
      evol singletonRow t 0 = evol eastAlteration t 0 := by
    simpa [singletonRow, eastAlteration, run_spec, rowOf, Int.toNat_natCast, show ¬ (t:Int)<0 by omega]
      using prefix_at 349 0 1 (1 ||| (1 <<< 120)) words t (by omega)
  constructor
  · intro t ht
    induction t with
    | zero =>
      intro p hp
      by_cases p0 : p=0
      · subst p; exact centre 0 (by omega)
      · simp [evol, singletonRow, eastAlteration, rowOf, show p<0 by omega]
    | succ t ih =>
      intro p hp
      by_cases p0 : p=0
      · subst p; exact centre (t+1) ht
      · rw [evol, evol, ih (by omega) _ (by omega), ih (by omega) _ hp, ih (by omega) _ (by omega)]
  · simp only [singletonRow, eastAlteration, run_spec, rowOf]
    decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem singleton_neighbours_348 :
    evol singletonRow 348 (-1) = true ∧ evol singletonRow 348 (-2) = true := by
  simp only [singletonRow, run_spec, rowOf]
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem singleton_reset_339 :
    evol singletonRow 339 (-2) = false ∧ evol singletonRow 339 (-1) = true ∧
    evol singletonRow 339 0 = false := by
  simp only [singletonRow, run_spec, rowOf]
  decide

end WhiteTicks
