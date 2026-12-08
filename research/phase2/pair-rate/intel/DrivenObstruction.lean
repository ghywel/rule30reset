import Ruliology.CellularAutomata.Rule30Ether

/-! The kit's left-asymptotic preimage pair (Rule30Equivalents.Preimages,
`pairL` and `pairR`), shifted so that its common black cell is site 1.
The resulting obstruction is uniform over *every* boundary drive. -/
namespace DrivenObstruction
open Ruliology.CellularAutomata
open Rule30Ether (drv drv_col0 drv_init)
open Rule30Jen (rule)

def first (i : Nat) := decide (i=1 ∨ (2≤i ∧ (i%4=3 ∨ i%4=0)))
def second (i : Nat) := decide (i=1 ∨ (2≤i ∧ i%4=2))

theorem first_discrepancy : first 1 = second 1 ∧ first 2 ≠ second 2 := by decide

private theorem local_tail (i : Nat) (h : 2≤i) :
    rule (first i) (first (i+1)) (first (i+2)) =
      rule (second i) (second (i+1)) (second (i+2)) := by
  have h1 : 2≤i+1 := by omega
  have h2 : 2≤i+2 := by omega
  have hn : i≠1 := by omega
  have hn1 : i+1≠1 := by omega
  have hn2 : i+2≠1 := by omega
  simp only [first,second,h,h1,h2,hn,hn1,hn2,false_or,true_and]
  by_cases r : i%4=0
  · rw [r,show (i+1)%4=1 by omega,show (i+2)%4=2 by omega]; decide
  by_cases s : i%4=1
  · rw [s,show (i+1)%4=2 by omega,show (i+2)%4=3 by omega]; decide
  by_cases t : i%4=2
  · rw [t,show (i+1)%4=3 by omega,show (i+2)%4=0 by omega]; decide
  rw [show i%4=3 by omega,show (i+1)%4=0 by omega,show (i+2)%4=1 by omega]; decide

theorem common_successor (c : Nat → Bool) (p : Nat) : drv c first 1 p = drv c second 1 p := by
  rcases p with _ | p
  · rfl
  rcases p with _ | p
  · cases h : c 0 <;> simp [drv,first,second,rule,h]
  rcases p with _ | p
  · rfl
  · exact local_tail (p+2) (by omega)

theorem coalesced (c : Nat → Bool) (n p : Nat) :
    drv c first (n+1) p = drv c second (n+1) p := by
  induction n generalizing p with
  | zero => exact common_successor c p
  | succ n ih =>
    cases p with
    | zero => rfl
    | succ p =>
      change rule (drv c first (n+1) p) (drv c first (n+1) (p+1)) (drv c first (n+1) (p+2)) = _
      rw [ih p,ih (p+1),ih (p+2)]; rfl

private theorem local_window (c x y : Nat → Bool) (L : Nat)
    (agree : ∀ i, 1≤i → i≤L → x i = y i) :
    ∀ t p, p+t ≤ L → drv c x t p = drv c y t p := by
  intro t
  induction t with
  | zero =>
    intro p hp
    cases p with
    | zero => rfl
    | succ p => exact agree (p+1) (by omega) (by omega)
  | succ t ih =>
    intro p hp
    cases p with
    | zero => rfl
    | succ p => simp only [drv, ih p (by omega), ih (p+1) (by omega), ih (p+2) (by omega)]

/-- For each horizon and each boundary word there are finite prescriptions
whose first difference is site 2, yet the entire site-1 traces agree to
that horizon. All extensions of the two prescribed prefixes work. -/
theorem shielded_prefixes (c x y : Nat → Bool) (L : Nat)
    (left : ∀ i, 1≤i → i≤L → x i = first i)
    (right : ∀ i, 1≤i → i≤L → y i = second i) :
    ∀ t < L, drv c x t 1 = drv c y t 1 := by
  intro t ht
  rw [local_window c x first L left t 1 (by omega),
    local_window c y second L right t 1 (by omega)]
  cases t with
  | zero => rfl
  | succ t => exact coalesced c t 1

end DrivenObstruction
