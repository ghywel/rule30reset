import Rule30Submission

open Ruliology.CellularAutomata Rule30P2Bridge
open Rule30Submission.Rule30WesternCut Rule30Submission.Rule30LagTwoStrips
open Rule30Submission.Rule30SourceObservables (bit)

theorem zero_block_at_d_eq_p {x : Int → Bool} {e c : Int} {j s p a : Nat}
    (h : Doubles x e j s p) (late : j + 2*(s+p+1) + (c-e).natAbs ≤ a) :
    sumTo (fun i => spinPair x (a+i) (a+i+p+1) c (c+1-p) -
      2*charge x e j c p (a+i)) (2*p) = 0 := by
  let v i := landingBit x e j c p (a+i)
  have rest (i : Nat) :
      spinPair x (a+i) (a+i+p+1) c (c+1-p) -
        2*charge x e j c p (a+i) = -1 + 2*v i := by
    have eq := boundary_reading (c := c) (t := a+i) p h (by omega)
    dsimp only [v]
    omega
  have linear (n : Nat) :
      sumTo (fun i => -1+2*v i) n = -(n : Int)+2*sumTo v n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [sumTo_succ, sumTo_succ, ih]; omega
  have after : s ≤ firstDriver e j c a := by
    unfold firstDriver landingTime steps
    split <;> omega
  have count (n : Nat) : sumTo (fun i => (1 : Int)) n = n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [sumTo_succ, ih]; rfl
  have shifted (i : Nat) : shiftBit (Rule30FiniteDiagonals.Ld x e (j+1)) p
      (firstDriver e j c a+i) = 1 := by
    unfold shiftBit
    rw [h.2 _ (by omega)]
    cases Rule30FiniteDiagonals.Ld x e (j+1) (firstDriver e j c a+i) <;> decide
  rw [sumTo_congr _ _ _ (fun i _ => rest i), linear]
  change -(↑(2*p) : Int) + 2*sumTo (fun i => landingBit x e j c p (a+i)) (2*p) = 0
  rw [landing_sum x e c j p a p (by omega), sumTo_congr _ _ _ (fun i _ => shifted i), count]
  omega

theorem even_offset_zero_strip {x : Int → Bool} {e c : Int} {j k s S p q t : Nat}
    (hj : Doubles x e j s p) (hk : Doubles x e k S q)
    (hjt : j + 2*(s+p+1) + (c-e).natAbs ≤ t)
    (hkt : k + 2*(S+q+1) + (c-e).natAbs ≤ t) :
    strip x e j k c 0 t = 0 := by
  rw [strip_tick hj hk hjt hkt]
  unfold landingBit shiftBit
  simp [bit]
