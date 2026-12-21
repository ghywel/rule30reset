module
public import Parity

/-!
# Which side must supply the interruption between consecutive double lives?

Start at the first white of 00, then 110 110 ... . The fifth launch
comes 13 ticks after that first white, the sixth 16 ticks after it.
The six strict eastern cells reach a set closed under 011. At each launch
from the fifth onwards, their first bit cannot be white at both this
and the next launch. This determines where a west interruption is compulsory.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EventWords
open Rule30Jen Rule30Realization

def doubleColour (k : Nat) := decide (k > 0 ∧ k % 3 ≠ 1)

private abbrev Strip := Bool × Bool × Bool × Bool × Bool × Bool

private def window (x : History) (t : Nat) (j : Int) : Strip :=
  (x t (j+1), x t (j+2), x t (j+3), x t (j+4), x t (j+5), x t (j+6))

private def index : Strip → Nat
  | (a,b,c,d,e,f) => a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat + 16*e.toNat + 32*f.toNat

private def move (l : Bool) (w : Strip) (r : Bool) : Strip :=
  let (a,b,c,d,e,f) := w
  (rule l a b, rule a b c, rule b c d, rule c d e, rule d e f, rule e f r)

private theorem advance {x : History} (law : Law x) (t : Nat) (j : Int) :
    window x (t+1) j = move (x t j) (window x t j) (x t (j+7)) := by
  unfold Law at law
  simp only [window, move, law, Int.add_sub_cancel,
    show j+2-1=j+1 by omega,show j+3-1=j+2 by omega,show j+4-1=j+3 by omega,
    show j+5-1=j+4 by omega,show j+6-1=j+5 by omega,show j+1+1=j+2 by omega,
    show j+2+1=j+3 by omega,show j+3+1=j+4 by omega,show j+4+1=j+5 by omega,
    show j+5+1=j+6 by omega,show j+6+1=j+7 by omega]

/-- Sets of possible six-cell strips. The low bit of an index represents site +1.
The checks allow a completely independent exterior bit at each step. -/
private def allowed (k : Nat) (w : Strip) : Bool :=
  let sets : List Nat := [
    0xffffffffffffffff, 0xfbebfaebbb6afaeb, 0xaa6bba6bab6aba6b, 0x5597759757957517,
    0xe7d7e4d66695e4c6, 0xcbea8aaa896a9aaa, 0x5595711555957115, 0xe2d7a4d66295a4c6,
    0xcbea8aaa896a8aaa, 0x5515711555157115, 0xe2d6a4d66294a4c6, 0xcaea8aaa886a8aaa,
    0x5515511555155115, 0xe2c6a4c66284a4c6]
  (sets.getD k 0).testBit (index w)

private theorem entry : ∀ a b c d e f, allowed 0 (a,b,c,d,e,f) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem step : ∀ (i : Fin 13) a b c d e f g,
    let w := (a,b,c,d,e,f)
    (!allowed i w || allowed (i.val+1) (move (doubleColour i) w g)) = true := by
  decide +kernel

set_option maxHeartbeats 2500000 in
private theorem closed : ∀ a b c d e f r u v,
    let w := (a,b,c,d,e,f)
    let y := move false w r
    let z := move true y u
    let h := move true z v
    (!allowed 13 w || (allowed 13 h && y.1 && !z.1 && (w.1 || h.1))) = true := by
  decide +kernel

variable {x : History} {s : Nat} {j : Int}

private theorem enter (law : Law x) (drive : ∀ k, k<13 → x (s+k) j = doubleColour k) :
    allowed 13 (window x (s+13) j) = true := by
  suffices ∀ k, k≤13 → allowed k (window x (s+k) j) = true from this 13 (by decide)
  intro k
  induction k with
  | zero => exact fun _ => entry _ _ _ _ _ _
  | succ k ih =>
    intro hk
    rw [← Nat.add_assoc, advance law, drive k hk]
    have a := ih (by omega)
    have u : ∀ (w : Strip) (g : Bool), allowed k w = true →
        allowed (k+1) (move (doubleColour k) w g) = true := by
      rintro ⟨a,b,c,d,e,f⟩ g h
      have q := step ⟨k,hk⟩ a b c d e f g
      simp only [h,Bool.not_true,Bool.false_or] at q
      exact q
    exact u _ _ a

private theorem block (law : Law x) (inSet : allowed 13 (window x s j) = true)
    (white : x s j = false) (born : x (s+1) j = true) (surv : x (s+2) j = true) :
    allowed 13 (window x (s+3) j) = true ∧ x (s+1) (j+1) = true ∧
      x (s+2) (j+1) = false ∧ (x s (j+1) || x (s+3) (j+1)) = true := by
  have u : ∀ (w : Strip) r b c, allowed 13 w = true →
      let y := move false w r
      let z := move true y b
      let h := move true z c
      allowed 13 h = true ∧ y.1 = true ∧ z.1 = false ∧ (w.1 || h.1) = true := by
    rintro ⟨a,b,c,d,e,f⟩ r u v t
    have q := closed a b c d e f r u v
    simp only [t,Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.not_eq_true',
      and_assoc] at q
    exact q
  change allowed 13 (window x (s+3) j) = true ∧ (window x (s+1) j).1 = true ∧
      (window x (s+2) j).1 = false ∧ ((window x s j).1 || (window x (s+3) j).1) = true
  rw [advance law (s+2), advance law (s+1), advance law s, white, born, surv]
  exact u _ _ _ _ inSet

private theorem launch (law : Law x) (n : Nat)
    (drive : ∀ k, k<13+3*n → x (s+k) j = doubleColour k) :
    allowed 13 (window x (s+(13+3*n)) j) = true := by
  induction n with
  | zero => exact enter law drive
  | succ n ih =>
    have aux : ∀ i, i≤2 → x (s+(13+3*n)+i) j = decide (i≠0) := by
      intro i hi
      rw [Nat.add_assoc, drive _ (by omega), doubleColour, decide_eq_decide]
      omega
    rw [show s+(13+3*(n+1))=s+(13+3*n)+3 by omega]
    exact (block law (ih (fun k h => drive k (by omega))) (aux 0 (by decide))
      (aux 1 (by decide)) (aux 2 (by decide))).1

/-- On a centre word starting 00 110 110 ..., consider any pair of
successive double lives from lives 5 and 6 onwards. At least one of
the two births has a western empty. On the intervening death and
rebirth exactly one of the eastern death-date and western birth-date
transitions is empty. The test needs no final death. -/
theorem double_pair (law : Law x) (n : Nat)
    (drive : ∀ k, k ≤ 18 + 3*n → x (s+k) j = doubleColour k) :
    let t := s + (13+3*n)
    (emptyAt x t (j-1) || emptyAt x (t+3) (j-1)) = true ∧
      emptyAt x (t+2) (j+1) = !emptyAt x (t+3) (j-1) ∧
      x (t+1) (j+1) = true ∧ x (t+2) (j+1) = false := by
  have aux : ∀ i, i≤5 → x (s+(13+3*n)+i) j = decide (i%3≠0) := by
    intro i hi
    rw [Nat.add_assoc, drive _ (by omega), doubleColour, decide_eq_decide]
    omega
  have h := block law (launch (s:=s) (j:=j) law n (fun k h => drive k (by omega)))
    (aux 0 (by decide)) (aux 1 (by decide)) (aux 2 (by decide))
  have a := west_birth law (aux 0 (by decide)) (aux 1 (by decide))
  have b := west_birth law (aux 3 (by decide)) (aux 4 (by decide))
  rw [aux 2 (by decide), show decide (2%3≠0) = true by decide, Bool.true_and] at a
  rw [show s+(13+3*n)+3+2=s+(13+3*n)+5 by omega, aux 5 (by decide),
    show decide (5%3≠0) = true by decide, Bool.true_and] at b
  dsimp only
  rw [Nat.add_zero] at a
  rw [a,b]
  refine ⟨h.2.2.2,?_,h.2.1,h.2.2.1⟩
  rw [emptyAt, h.2.2.1, Bool.false_or]

end Ruliology.CellularAutomata.Rule30EventWords
