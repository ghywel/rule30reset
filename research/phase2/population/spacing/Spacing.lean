module
public import Census

/-! Population around the alternating row. We count a four-bit word at its
second letter. The finite footprint has one white sample of padding at
either end. With black endpoints this counts only interior occurrences
of 0000 and includes a terminal 11 followed by two exterior whites in 1100. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Spacing
open Rule30Jen Rule30Census

def same (x : Row) (i : Int) := x i == x (i+1)
def bb (x : Row) (i : Int) := x i && x (i+1)
def ww (x : Row) (i : Int) := !x i && !x (i+1)

/-- The k-th reading obtained by switching the alternating reference at
each equal pair encountered before it. -/
def read (s : Row) (a : Int) (first : Bool) : Nat → Bool
  | 0 => first
  | k+1 => if s (a+k) then read s a first k else !(read s a first k)

theorem rebuild (x : Row) (a : Int) (k : Nat) :
    read (same x) a (x a) k = x (a+k) := by
  induction k with
  | zero => simp [read]
  | succ k ih =>
    rw [read, ih, show a+↑(k+1) = a+k+1 by omega]
    unfold same
    cases x (a+k) <;> cases x (a+k+1) <;> rfl

/-- The equal-pair indicators alone need the two colours for this local update. -/
theorem advance (x : Row) (i : Int) :
    same (child x) i = (same x (i-1) ^^ ww x i ^^ ww x (i+1)) ∧
    ww (child x) i =
      ((bb x (i-1) && !ww x (i+1)) || (ww x (i-1) && ww x i && ww x (i+1))) := by
  unfold same child bb ww
  simp only [show i-1+1=i by omega, show i+1-1=i by omega]
  cases x (i-1) <;> cases x i <;> cases x (i+1) <;> cases x (i+1+1) <;> decide

/-- On a row starting and ending black, the difference between
internal 11 and 00 counts is twice the excess over the alternating row. -/
theorem pair_count (x : Row) (a : Int) (t : Nat) (l : x a = true)
    (r : x (a+↑(2*t : Nat)) = true) :
    (count (bb x) a (2*t) : Int) - count (ww x) a (2*t) =
      2 * ((count x a (2*t+1) : Int) - (t+1 : Int)) := by
  have id (n : Nat) : (count (bb x) a n : Int) - count (ww x) a n =
      2*(count x a n : Int) - n - bit (x a) + bit (x (a+n)) := by
    induction n with
    | zero => simp [count] <;> omega
    | succ n ih =>
      have loc : (bit (bb x (a+n)) : Int) - bit (ww x (a+n)) =
          (bit (x (a+n)) : Int) + bit (x (a+n+1)) - 1 := by
        unfold bb ww
        cases x (a+n) <;> cases x (a+n+1) <;> decide
      simp only [count]
      rw [show a+↑(n+1)=a+n+1 by omega]
      omega
  have res := id (2*t)
  rw [l,r] at res
  rw [count,r]
  have : bit true = 1 := rfl
  omega

def w1001 (x : Row) (i : Int) := x (i-1) && ww x i && x (i+1+1)
def w0000 (x : Row) (i : Int) := !x (i-1) && ww x i && !x (i+1+1)
def w1100 (x : Row) (i : Int) := bb x (i-1) && ww x (i+1)
def finish (x : Row) (i : Int) := x i && !(x (i+1))

def c (x : Row) (i : Int) : Int :=
  - ↑(bit (!x (i-1) && (x i || x (i+1))))
def d (x : Row) (i : Int) : Int :=
  (bit (bb x (i-1)) : Int) - bit (x (i-1) && ww x i)

private theorem local_step (x : Row) (i : Int) :
    (bit (x i) : Int) + bit (child x i) - 1 =
      (bit (w1001 x i) : Int) - bit (w0000 x i) + c x (i+1) - c x i ∧
    (bit (finish (child x) i) : Int) - bit (finish x i) =
      (bit (w1100 x i) : Int) - bit (w1001 x i) + d x (i+1) - d x i := by
  unfold c d finish w1100 w1001 w0000 child bb ww
  simp only [show i-1+1=i by omega, show i+1-1=i by omega]
  cases x (i-1) <;> cases x i <;> cases x (i+1) <;> cases x (i+1+1) <;> decide

theorem crop (x : Row) (a : Int) (n : Nat) :
    (count x a n : Int) + count (child x) a n - n =
      (count (w1001 x) a n : Int) - count (w0000 x) a n + c x (a+n) - c x a ∧
    (count (finish (child x)) a n : Int) - count (finish x) a n =
      (count (w1100 x) a n : Int) - count (w1001 x) a n + d x (a+n) - d x a := by
  induction n with
  | zero => simp [count] <;> omega
  | succ n ih =>
    have step := local_step x (a+n)
    simp only [count,show a+↑(n+1)=a+n+1 by omega]
    omega

/-- Gaps of size two contribute +1, gaps of size three contribute 0,
and longer gaps contribute −1 per overlapping 0000. -/
theorem balances {x : Row} {a : Int} {t : Nat} (pad : Padded x a (2*t+3))
    (l : x (a+1) = true) :
    let n := 2*t+3
    ((count x a n : Int) - (t+1 : Int)) + ((count (child x) a n : Int) - (t+2 : Int)) =
      1 + (count (w1001 x) a n : Int) - count (w0000 x) a n ∧
    (count (finish (child x)) a n : Int) - count (finish x) a n =
      (count (w1100 x) a n : Int) - count (w1001 x) a n := by
  let n := 2*t+3
  have endc : c x (a+n) = 0 := by
    simp [c,bit,pad (a+n) (by unfold n; omega),pad (a+n+1) (by unfold n; omega)]
  have endd : d x (a+n) = 0 := by
    simp [d,bb,bit,pad (a+n-1) (by unfold n; omega)]
  have begin_c : c x a = -1 := by simp [c,bit,pad (a-1) (by omega),l]
  have begin_d : d x a = 0 := by simp [d,bb,bit,pad (a-1) (by omega)]
  have h := crop x a n
  rw [endc,endd,begin_c,begin_d] at h
  dsimp only
  unfold n at h
  omega

theorem seed (t : Nat) :
    let a := -(t : Int)-1
    let n := 2*t+3
    let x := cell t
    ((count x a n : Int) - (t+1 : Int)) + ((count (cell (t+1)) a n : Int) - (t+2 : Int)) =
      1 + (count (w1001 x) a n : Int) - count (w0000 x) a n ∧
    (count (finish (cell (t+1))) a n : Int) - count (finish x) a n =
      (count (w1100 x) a n : Int) - count (w1001 x) a n := by
  exact balances (seed_padded t) (by simpa using cell_left_edge t)

end Ruliology.CellularAutomata.Rule30Spacing
