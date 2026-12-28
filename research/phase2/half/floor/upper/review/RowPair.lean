/- claudeM5 (M378), review of S67. The blacks in a row and in the row below it are counted exactly by the words
0000 and 1001. No table and no search. Compiles in 0.2 s against the kit's `Rule30BulkStationaryDensity`. -/
import Ruliology.CellularAutomata.Rule30BulkStationaryDensity
open Ruliology.CellularAutomata
/-- The number of true values of `f` at `q, …, q+K-1`. -/
def cnt (f : Int → Bool) (q : Int) : Nat → Nat
  | 0 => 0
  | k + 1 => cnt f q k + (f (q + k)).toNat
def is1001 (y : Int → Bool) (q : Int) : Bool := y q && !y (q+1) && !y (q+2) && y (q+3)
def is0000 (y : Int → Bool) (q : Int) : Bool := !y q && !y (q+1) && !y (q+2) && !y (q+3)
def is1000 (y : Int → Bool) (q : Int) : Bool := y q && !y (q+1) && !y (q+2) && !y (q+3)
theorem cell (a b c d e : Bool) : (Rule30Jen.rule b c d).toNat + b.toNat + (!a && !b && !c && !d).toNat +
    (a && !b && !c && !d).toNat = 1 + (b && !c && !d && e).toNat + (b && !c && !d && !e).toNat := by
  revert a b c d e; decide
/-- Row `y` and the row `z` below it, exactly: blacks + #0000 = K + #1001, up to one word at each end. -/
theorem row_pair (y z : Int → Bool) (h : ∀ i, z i = Rule30Jen.rule (y (i-1)) (y i) (y (i+1))) (p : Int) (K : Nat) :
    cnt z p K + cnt y (p-1) K + cnt (is0000 y) (p-2) K + (is1000 y (p-2)).toNat =
      K + cnt (is1001 y) (p-1) K + (is1000 y (p-2+K)).toNat := by
  induction K with
  | zero => simp [cnt]
  | succ k ih =>
    have c := cell (y (p-2+k)) (y (p-1+k)) (y (p+k)) (y (p+k+1)) (y (p+k+2))
    have e := h (p+k)
    rw [show p+(k:Int)-1 = p-1+k by omega] at e
    simp only [cnt, is0000, is1000, is1001, e] at ih ⊢
    rw [show p-2+(k:Int)+1 = p-1+k by omega, show p-2+(k:Int)+2 = p+k by omega, show p-2+(k:Int)+3 = p+k+1 by omega] at ih ⊢
    rw [show p-1+(k:Int)+1 = p+k by omega, show p-1+(k:Int)+2 = p+k+1 by omega, show p-1+(k:Int)+3 = p+k+2 by omega,
      show p-2+((k+1:Nat):Int) = p-1+k by omega, show p-1+(k:Int)+1 = p+k by omega, show p-1+(k:Int)+2 = p+k+1 by omega,
      show p-1+(k:Int)+3 = p+k+2 by omega]
    omega
/-- A pair 1001 becomes 111 one tick later, two cells in. -/
theorem pair_to_three (a b c d e : Bool) (h : (a && !b && !c && d) = true) :
    (Rule30Jen.rule a b c && Rule30Jen.rule b c d && Rule30Jen.rule c d e) = true := by
  revert a b c d e; decide
#print axioms row_pair
