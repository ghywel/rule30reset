import WestRead
import EastInverse

/-!
At a late black tick, two earlier observations at -8 determine the site
at +2. Their time offsets are both shorter than the distance ten.
-/

namespace PhaseTwo.Across
open Ruliology.CellularAutomata Rule30Jen Rule30Ether Rule30AlternatingArrivals
open PhaseTwo.WestRead PhaseTwo.EastInverse

private theorem even {T : Nat} (h : AltCenter T) (n : Nat) :
    alt (T+2*n) true 8 := by
  intro j _
  rcases Nat.mod_two_eq_zero_or_one j with p|p
  · rw [show T+2*n+j=T+2*(n+j/2) by omega,(h _).1]; simp [p]
  · rw [show T+2*n+j=T+2*(n+j/2)+1 by omega,(h _).2]; simp [p]

private theorem odd {T : Nat} (h : AltCenter T) (n : Nat) :
    alt (T+2*n+1) false 8 := by
  intro j _
  rcases Nat.mod_two_eq_zero_or_one j with p|p
  · rw [show T+2*n+1+j=T+2*(n+j/2)+1 by omega,(h _).2]; simp [p]
  · rw [show T+2*n+1+j=T+2*(n+j/2+1) by omega,(h _).1]; simp [p]

private theorem join : ∀ a b c : Bool, (a && b)=false →
    recover a b c = (!xor a b || (a && c)) := by decide +kernel

/-- At tick B = T+2*n+2 read -8 at B-6 and B-3. The only way to see
a white at +2 is a black followed by a white at the two earlier times. -/
theorem ten {T : Nat} (h : AltCenter T) (n : Nat) (age : 35 ≤ n) :
    cell (T+2*n+2) 2 = (!cell (T+2*n-4) (-8) || cell (T+2*n-1) (-8)) := by
  have a := even h (n-2)
  have b := odd h (n-1)
  rw [show T+2*(n-2)=T+2*n-4 by omega] at a
  rw [show T+2*(n-1)+1=T+2*n-1 by omega] at b
  have v := black (t:=T+2*n-4) (fun j l => a j (by omega))
  have w := white (t:=T+2*n-1) (fun j l => b j (by omega))
  rw [a 8 (by decide),show T+2*n-4+5=T+2*n+1 by omega,
    show T+2*n-4+7=T+2*(n+1)+1 by omega] at v
  rw [b 8 (by decide),show T+2*n-1+2=T+2*n+1 by omega,
    show T+2*n-1+6=T+2*(n+2)+1 by omega] at w
  have zero := isolated (h n).2 (by rw [show T+2*n+1+1=T+2*(n+1) by omega]; exact (h _).1)
  rw [show T+2*n+1+2=T+2*(n+1)+1 by omega] at zero
  change second trueRight T n = _
  rw [inverse trueRight_isR30 h.alt _ age,v,w]
  simp
  exact join _ _ _ zero

end PhaseTwo.Across
