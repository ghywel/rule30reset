import Ruliology.CellularAutomata.Rule30Prize
import Ruliology.CellularAutomata.Rule30Realization

/-! Cells just after a first western passage. In the pre-arrival row the
    new site is white in both copies and the old front is white in Q.
    The common bits farther west are free in the fair-west filtration. -/
namespace ArrivalEcho

open Ruliology.CellularAutomata Rule30Jen Rule30Realization

private def two (a b c d e : Bool) : Bool :=
  rule (rule a b c) (rule b c d) (rule c d e)

private def three (a b c d e f g : Bool) : Bool :=
  rule (two a b c d e) (two b c d e f) (two c d e f g)

private theorem evol_two (x : Int → Bool) (j : Int) :
    evol x 2 j = two (x (j-2)) (x (j-1)) (x j) (x (j+1)) (x (j+2)) := by
  simp only [evol,two]
  congr 1 <;> congr 1 <;> congr 1 <;> omega

private theorem evol_three (x : Int → Bool) (j : Int) :
    evol x 3 j = three (x (j-3)) (x (j-2)) (x (j-1)) (x j)
      (x (j+1)) (x (j+2)) (x (j+3)) := by
  change rule (evol x 2 (j-1)) (evol x 2 j) (evol x 2 (j+1)) = _
  simp only [evol_two,three]
  congr 1 <;> congr 1 <;> congr 1 <;> omega

private theorem local_echo : ∀ w v u a b c d : Bool,
    xor (two v u false false a) (two v u false true c) = (!u && !a) ∧
    xor (three w v u false false a b) (three w v u false true c d) = (v || a || b) := by
  decide

/-- Start on the crossing's preceding ordinary row. Tick 1 is the first
    difference at j. Its damage one and two more ticks later has these forms. -/
theorem physical_echo (Q B : Int → Bool) (j : Int)
    (west : ∀ k, j-3 ≤ k → k ≤ j → Q k = B k)
    (target : Q j = false) (q : Q (j+1) = false) (b : B (j+1) = true) :
    xor (evol Q 2 j) (evol B 2 j) = (!(Q (j-1)) && !(Q (j+2))) ∧
    xor (evol Q 3 j) (evol B 3 j) = (Q (j-2) || Q (j+2) || Q (j+3)) := by
  simp only [evol_two,evol_three,← west j (by omega) (by omega),
    ← west (j-1) (by omega) (by omega), ← west (j-2) (by omega) (by omega),
    ← west (j-3) (by omega) (by omega),target,q,b]
  exact local_echo _ _ _ _ _ _ _

/-- The apex at tick t whose raw initial interval starts at i. -/
def cone (x : Nat → Bool) : Nat → Nat → Bool
  | 0, i => x i
  | t+1, i => rule (cone x t i) (cone x t (i+1)) (cone x t (i+2))

theorem cone_physical (x : Int → Bool) (base : Int) (t i : Nat) :
    cone (fun k : Nat => x (base+k)) t i = evol x t (base+(i:Int)+t) := by
  induction t generalizing i with
  | zero => simp [cone,evol]
  | succ t ih =>
    simp only [cone,evol,ih]
    congr 1 <;> congr 1 <;> omega

private def window (w e : Nat) (old : Bool) (k : Nat) : Bool :=
  if k < 4 then w.testBit k else if k = 4 then false else if k = 5 then old else e.testBit (k-6)

-- The initial left endpoint is j-4. At times 1,2,3, the apex at offset
-- 3-t reads the cell west of j and the next apex reads j itself.
private def trial (q b : Nat → Bool) (t : Nat) : Bool :=
  xor (cone q t (4-t)) (cone b t (4-t)) && !cone q t (3-t)

private def passage (q b : Nat → Bool) : Nat :=
  if trial q b 1 then 1 else if trial q b 2 then 2 else if trial q b 3 then 3 else 0

private def countWest (f : Nat → Bool) : Nat :=
  ((List.range 16).filter f).length

/-- For fixed eastern cells and sixteen equally weighted common western
    words: E2 = 4 N3 + 2 N2, where Nl counts a first next passage at l. -/
theorem short_passages : ∀ e b : Fin 16,
    let lengthAt := fun w => passage (window w e false) (window w b true)
    let n := fun l => countWest (fun w => lengthAt w == l)
    let echo := countWest (fun w =>
      xor (cone (window w e false) 3 1) (cone (window w b true) 3 1))
    n 1 = 8 ∧ n 2 = (if e.val.testBit 0 then 0 else 2) ∧
    n 3 = (if e.val.testBit 0 then 4 else if e.val.testBit 1 then 3 else 1) ∧
    echo = 4*n 3 + 2*n 2 := by
  set_option maxHeartbeats 0 in decide +kernel

private def goodWithinThree (w e b : Nat) : Bool :=
  let q := window w e false
  let r := window w b true
  let t := passage q r
  if t = 0 then false else
    let white := if cone q t (4-t) then r else q
    cone white t (5-t) || cone white t (6-t)

/-- Within three ticks the next arrival exists with a nonzero eastern
    pair on at least 5 of 16 western words from 00, and at least 10 of
    16 from every other type, for every eastern completion. -/
theorem three_tick_transfer : ∀ e b : Fin 16,
    (if e.val % 4 = 0 then 5 else 10) ≤ countWest (fun w => goodWithinThree w e b) := by
  set_option maxHeartbeats 0 in decide +kernel

end ArrivalEcho
