module
public import Ruliology.CellularAutomata.Rule30AppendPairDensity

/-!
Count cells on matched east-first windows in a right-edge append chain.
The known append_orbit_bits supplies the complete spatial comparison.
Window parameter w counts positions after the tip, so width = w + 1.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30StripeTally
open Rule30AppendPairDensity Rule30LiftedSaturation

def tallyRow (y w t : Nat) : Int :=
  let x := (orbit y t).testBit
  2 * ((x 0).toNat + (innerCount x (w+2*t) : Int)) - ((w : Int) + 2*t + 1)

def tally (y w : Nat) : Nat → Int
  | 0 => 0
  | t+1 => tally y w t + tallyRow y w t

def sign (y t : Nat) : Int := if (orbit y t).testBit 1 then -1 else 1

theorem inserted (x : Nat → Bool) (w : Nat) :
    innerCount (appendEdge x) (w+1) = innerCount x w + (!(x 1)).toNat := by
  induction w with
  | zero => simp [innerCount,appendEdge]
  | succ w ih =>
    rw [innerCount,ih,innerCount]
    change _ + (x (w+1)).toNat = _
    omega

theorem one {y z : Nat} (h : Appends z y) (w t : Nat) :
    tallyRow z (w+1) t = tallyRow y w t + sign y t := by
  simp only [tallyRow,sign,append_orbit_bits h t, show w+1+2*t=w+2*t+1 by omega,
    inserted, testBit_zero_of_odd (orbit_odd h.1 t), appendEdge]
  cases he : (orbit y t).testBit 1 <;> simp <;> omega

theorem alternate {y : Nat} (hy : y%2=1) (t : Nat) :
    sign y t = if t%2=0 then sign y 0 else -sign y 0 := by
  unfold sign
  rw [orbit_testBit_one hy t]
  rcases Nat.mod_two_eq_zero_or_one t with h|h <;>
    cases hb : y.testBit 1 <;> simp [orbit,h,hb]

theorem chain {n y z : Nat} (h : Chain n y z) (w t : Nat) :
    tallyRow z (w+n) t = tallyRow y w t + (if n%2=0 then 0 else sign y t) ∧
    sign z t = if n%2=0 then sign y t else -sign y t := by
  induction h with
  | nil _ => simp
  | @next n y z u hh hu ih =>
    have flip : sign u t = -sign z t := by
      unfold sign
      rw [append_orbit_bits hu t]
      cases hb : (orbit z t).testBit 1 <;> simp [appendEdge,hb]
    rw [show w+(n+1)=w+n+1 by omega,one hu,flip,ih.1,ih.2]
    rcases Nat.mod_two_eq_zero_or_one n with a|a <;> simp [a, Nat.add_mod] <;> omega

theorem accumulated {n y z : Nat} (hy : y%2=1) (h : Chain n y z) (w N : Nat) :
    tally z (w+n) N = tally y w N +
      (if n%2=1 ∧ N%2=1 then sign y 0 else 0) := by
  induction N with
  | zero => simp [tally]
  | succ t ih =>
    rw [tally,tally,ih,(chain h w t).1,alternate hy t]
    rcases Nat.mod_two_eq_zero_or_one n with a|a <;>
      rcases Nat.mod_two_eq_zero_or_one t with b|b <;> simp [a,b,Nat.add_mod] <;> omega

theorem even_interval {n y z : Nat} (hy : y%2=1) (h : Chain n y z) (w a k : Nat) :
    tally z (w+n) (a+2*k) - tally z (w+n) a =
      tally y w (a+2*k) - tally y w a := by
  rw [accumulated hy h,accumulated hy h]
  rw [show (a+2*k)%2=a%2 by omega]
  omega

theorem pair_row (t : Nat) :
    tallyRow 3 1 t = tallyRow 1 0 t + if t%2=0 then 1 else -1 := by
  have h := one appends_3_1 0 t
  rw [alternate (by decide : 1%2=1)] at h
  exact h

theorem pair_total (N : Nat) :
    tally 3 1 N = tally 1 0 N + (↑(N%2) : Int) := by
  have h := accumulated (by decide : 1%2=1) (Chain.next (.nil 1) appends_3_1) 0 N
  rw [show sign 1 0 = 1 by decide] at h
  change tally 3 1 N = _ at h
  rcases Nat.mod_two_eq_zero_or_one N with a|a <;> simpa [a] using h

theorem pair_tie (N : Nat) :
    tally 3 1 N = 0 ↔
    (N%2=0 ∧ tally 1 0 N=0) ∨ (N%2=1 ∧ tally 1 0 N= -1) := by
  rw [pair_total]
  omega

end Ruliology.CellularAutomata.Rule30StripeTally
