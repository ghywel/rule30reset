module

public import Ruliology.CellularAutomata.Rule30ForcingWords

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SharpPrefix
open Rule30Jen Rule30Realization Rule30ForcingWords
open Rule30LightCone (evol_window evol_flip_leftmost)
open Rule30ZeroBoundaryBarriers (evol_restart)

/-- The diagonal conditions. At the first tick only the OR matters. -/
def Edge (X : Row) (K j : Nat) : Prop :=
  ∀ t : Nat, t < j →
    (1 ≤ t → evol X (K+t) (t+1) = decide (t%2 = 1)) ∧
    (evol X (K+t) (t+1) || evol X (K+t) (t+2)) = true

/-- Given the two common boundary values, a row on 0..t determines and
is determined by the next row on 1..t+1. Decode from the right. -/
private theorem east_step (X Y : Row) (t : Nat)
    (bit : 1 ≤ t → X (t+1) = Y (t+1))
    (gate : (X (t+1) || X (t+2)) = (Y (t+1) || Y (t+2))) :
    (∀ p : Int, 0 ≤ p → p ≤ t → X p = Y p) ↔
    (∀ p : Int, 1 ≤ p → p ≤ t+1 → evol X 1 p = evol Y 1 p) := by
  have pair (p : Int) (hp : 1 ≤ p) (ht : p ≤ t+1)
      (r : ∀ q : Int, p ≤ q → q ≤ t → X q = Y q) :
      evol X 1 p = evol Y 1 p ↔ X (p-1) = Y (p-1) := by
    have a : (X p || X (p+1)) = (Y p || Y (p+1)) := by
      by_cases b : p = t+1
      · rw [b, show (t:Int)+1+1 = t+2 by omega]; exact gate
      rw [r p (by omega) (by omega)]
      by_cases c : p = t
      · rw [c, bit (by omega)]
      rw [r (p+1) (by omega) (by omega)]
    change xor (X (p-1)) (X p || X (p+1)) = xor (Y (p-1)) (Y p || Y (p+1)) ↔ _
    rw [a, Bool.xor_left_inj]
  constructor
  · intro h p hp ht
    exact (pair p hp ht (fun q l u => h q (by omega) u)).2 (h _ (by omega) (by omega))
  · intro h
    suffices down : ∀ n : Nat, ∀ p : Int, 0 ≤ p → p ≤ t → (t:Int)+1-n ≤ p → X p = Y p from
      fun p hp ht => down (t+1) p hp ht (by omega)
    intro n
    induction n with
    | zero => intro p hp ht hb; omega
    | succ n ih =>
      intro p hp ht hb
      have a := (pair (p+1) (by omega) (by omega) (fun q l u => ih q (by omega) u (by omega))).1
        (h _ (by omega) (by omega))
      simpa using a

/-- With the east fixed, the next j center bits determine exactly the j
western cells by sensitivity at the left end of each light cone. -/
private theorem west_step (X Y : Row) (j : Nat)
    (east : ∀ p : Int, 0 ≤ p → p ≤ j → X p = Y p) :
    (∀ d : Nat, d ≤ j → evol X d 0 = evol Y d 0) ↔
    (∀ p : Int, -(j:Int) ≤ p → p ≤ j → X p = Y p) := by
  constructor
  · intro h
    suffices add : ∀ d : Nat, d ≤ j → ∀ p : Int, -(d:Int) ≤ p → p ≤ j → X p = Y p from
      add j (Nat.le_refl _)
    intro d
    induction d with
    | zero => exact fun _ => east
    | succ d ih =>
      intro hd p l u
      by_cases hp : -(d:Int) ≤ p
      · exact ih (by omega) p hp u
      rw [show p=0-↑(d+1) by omega]
      apply Decidable.byContradiction
      intro fail
      have neq := evol_flip_leftmost (x := Y) (x' := X) (d+1) 0
        (fun q a b => ih (by omega) q (by omega) (by omega)) (by
          exact (by decide : ∀ x y : Bool, x ≠ y → x = !y) _ _ fail)
      rw [h (d+1) hd] at neq
      simp at neq
  · intro h d hd
    exact evol_window (fun q l u => h q (by omega) (by omega))

/-- Under the diagonal conditions, the 2j+1 free readings agree exactly
when the radius-j patches j ticks into the readings agree. -/
theorem agree_edge {X Y : Row} {K j : Nat} (hX : Edge X K j) (hY : Edge Y K j) :
    (∀ s, s < 2*j+1 → evol X (K+s) 0 = evol Y (K+s) 0) ↔
    (∀ p : Int, -(j:Int) ≤ p → p ≤ (j:Int) → evol X (K+j) p = evol Y (K+j) p) := by
  have triangle (t : Nat) (ht : t ≤ j) :
      (∀ s, s ≤ t → evol X (K+s) 0 = evol Y (K+s) 0) ↔
      (∀ p : Int, 0 ≤ p → p ≤ t → evol X (K+t) p = evol Y (K+t) p) := by
    induction t with
    | zero =>
      constructor
      · intro h p l u
        rw [show p=0 by omega]
        exact h 0 (by omega)
      · intro h s hs
        rw [show s=0 by omega]
        exact h 0 (by omega) (by omega)
    | succ t ih =>
      have a := hX t (by omega)
      have b := hY t (by omega)
      have e := east_step (evol X (K+t)) (evol Y (K+t)) t
        (fun h => (a.1 h).trans (b.1 h).symm) (a.2.trans b.2.symm)
      simp only [evol_restart] at e
      constructor
      · intro h p l u
        by_cases z : p = 0
        · subst p; exact h (t+1) (by omega)
        exact e.mp ((ih (by omega)).mp (fun s hs => h s (by omega))) p (by omega) (by omega)
      · intro h s hs
        by_cases z : s = t+1
        · subst s; exact h 0 (by omega) (by omega)
        exact (ih (by omega)).mpr (e.mpr (fun p l u => h p (by omega) (by omega))) s (by omega)
  constructor
  · intro h
    have e := (triangle j (Nat.le_refl _)).mp (fun s hs => h s (by omega))
    apply (west_step _ _ _ e).mp
    intro d hd
    rw [evol_restart, evol_restart, Nat.add_assoc]
    exact h _ (by omega)
  · intro h s hs
    have e : ∀ p : Int, 0 ≤ p → p ≤ j → evol X (K+j) p = evol Y (K+j) p :=
      fun p l u => h p (by omega) u
    by_cases l : s ≤ j
    · exact (triangle j (Nat.le_refl _)).mpr e s l
    have a := (west_step _ _ _ e).mpr h (s-j) (by omega)
    rw [evol_restart, evol_restart, show K+j+(s-j)=K+s by omega] at a
    exact a

end Ruliology.CellularAutomata.Rule30SharpPrefix
