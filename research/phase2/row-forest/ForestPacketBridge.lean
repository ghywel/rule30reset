import Ruliology.CellularAutomata.Rule30RowForest
import ForestClock

/-! Translate a finite sweep meeting into equality of the two physical clearance
times defined by Dusty Galindo and OpenAI Codex in Rule30PrizeKit PR #610.
Ages are absolute, and a sweep born at r has crossed d columns when it first
stands at site d-r. -/

namespace RowForest.PacketBridge

open Ruliology.CellularAutomata Rule30RowForest RowForest.Clock

/-- Wheel w at age t is the singleton cell at site w-t. -/
def singletonWheel (w t : Nat) : Bool := Rule30Jen.cell t ((w : Int) - (t : Int))

/-- No assumption about a settled region is needed for this change of coordinates. -/
theorem cut_eq_waits (r d : Nat) :
    cut r (-(r:Int)) d = r + waits singletonWheel r d := by
  induction d with
  | zero => simp [cut, waits]
  | succ d ih =>
    rw [cut, ih, waits]
    have bit : singletonWheel (d + waits singletonWheel r d) (r + waits singletonWheel r d) =
        Rule30Jen.cell (r + waits singletonWheel r d) (-(r:Int)+d) := by
      unfold singletonWheel
      congr 1
      omega
    simp only [advance, bit]
    split <;> omega

/-- Equal ages at the same physical column continue through any common
number of further columns. Both paths read precisely the same physical cells. -/
theorem cut_continue {v u a b : Nat} {x y : Int}
    (sameSite : x + a = y + b) (sameAge : cut v x a = cut u y b) (n : Nat) :
    cut v x (a+n) = cut u y (b+n) := by
  induction n with
  | zero => simpa using sameAge
  | succ n ih =>
    change advance (x+((a+n:Nat):Int)) (cut v x (a+n)) =
      advance (y+((b+n:Nat):Int)) (cut u y (b+n))
    rw [ih, show x + ((a+n: Nat):Int) = y + ((b+n: Nat):Int) by omega]

/-- A physical meeting of roots r,r+1 before or just past column zero
gives equal Galindo centre clearances, so their half-open packet is empty. -/
theorem clearance_eq_of_meeting {r d : Nat} (inRange : d ≤ r+1)
    (met : cut r (-(r:Int)) d = cut (r+1) (-((r+1:Nat):Int)) (d+1)) :
    clearance r = clearance (r+1) := by
  let n := r+1-d
  have h := cut_continue (sameSite := (show -(r:Int)+(d:Int) =
      -((r+1:Nat):Int)+((d+1:Nat):Int) by omega)) met n
  rw [show d+n = r+1 by dsimp [n]; omega,
      show d+1+n = r+1+1 by dsimp [n]; omega] at h
  exact h

theorem clearance_eq_of_waits {r d : Nat} (inRange : d ≤ r+1)
    (met : r + waits singletonWheel r d = r+1 + waits singletonWheel (r+1) (d+1)) :
    clearance r = clearance (r+1) :=
  clearance_eq_of_meeting inRange (by simpa only [cut_eq_waits] using met)

/-- Agreement only on cells visited by the comparison path suffices. -/
theorem translated_waits {F G : Nat → Nat → Bool} {r delta d : Nat}
    (agree : ∀ i < d, let n := waits F r i
      G (i+n) (r+n+delta) = F (i+n) (r+n)) :
    waits G (r+delta) d = waits F r d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have prev := ih (fun i hi => agree i (by omega))
    have last := agree d (by omega)
    simp only [waits, prev]
    rw [show r + delta + waits F r d = r + waits F r d + delta by omega, last]

private theorem repeat_clock {f : Nat → Bool} {P : Nat}
    (clock : ∀ t, f (t+P) = f t) (t q : Nat) : f (t+q*P) = f t := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.succ_mul, ← Nat.add_assoc, clock, ih]

/-- Transfer a trace in a final clock to any late singleton root with the
same phase. W bounds all actually queried wheels on this path. -/
theorem late_waits {F : Nat → Nat → Bool} {r d W T P q : Nat}
    (range : ∀ i < d, i + waits F r i ≤ W)
    (clock : ∀ w ≤ W, ∀ t, F w (t+P) = F w t)
    (settled : ∀ w ≤ W, ∀ t ≥ T, singletonWheel w t = F w t)
    (late : T ≤ r+q*P) :
    waits singletonWheel (r+q*P) d = waits F r d := by
  apply translated_waits
  intro i hi
  have wi := range i hi
  dsimp only
  rw [settled _ wi _ (by omega), repeat_clock (clock _ wi)]

/-- A finite meeting in the final-wheel pattern yields an empty physical
packet for every sufficiently late root with that phase. Assumptions cover
only the two finite path ranges, prefix settling, its clock, and the observed
meeting. The starting age of the lower root must also put the meeting no
farther east than the centre cut. -/
theorem empty_of_final_meeting {F : Nat → Nat → Bool} {r d W T P q : Nat}
    (lowerRange : ∀ i < d, i + waits F r i ≤ W)
    (upperRange : ∀ i < d+1, i + waits F (r+1) i ≤ W)
    (clock : ∀ w ≤ W, ∀ t, F w (t+P) = F w t)
    (settled : ∀ w ≤ W, ∀ t ≥ T, singletonWheel w t = F w t)
    (met : r + waits F r d = r+1 + waits F (r+1) (d+1))
    (late : T ≤ r+q*P) (reach : d ≤ r+q*P+1) :
    clearance (r+q*P) = clearance (r+q*P+1) := by
  apply clearance_eq_of_waits reach
  have lo := late_waits lowerRange clock settled late
  have hi := late_waits upperRange clock settled (show T ≤ r+1+q*P by omega)
  rw [lo, show r+q*P+1 = r+1+q*P by omega, hi]
  omega

#print axioms cut_eq_waits
#print axioms clearance_eq_of_meeting
#print axioms empty_of_final_meeting

end RowForest.PacketBridge
