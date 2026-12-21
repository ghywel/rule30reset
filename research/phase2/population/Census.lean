module
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Counting births, survivors and deaths in Rule 30

Read the parent from west to east in the same coordinates as the child.
The interval [a,a+n) includes a white site on either side of the parent.
All child sites outside it are white. The two births 001 and 100 have
equal totals. Each occurs once per black run apart from cancellations
at single white gaps. The two boundary balances work on arbitrary crops.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Census
open Rule30Jen

abbrev Row := Int → Bool

def bit (b : Bool) : Nat := if b then 1 else 0

/-- Number of sites satisfying p in the n positions beginning at a. -/
def count (p : Row) (a : Int) : Nat → Nat
  | 0 => 0
  | n+1 => count p a n + bit (p (a+n))

def child (x : Row) (i : Int) := rule (x (i-1)) (x i) (x (i+1))

def lived (x y : Row) (i : Int) := x i && y i
def died (x y : Row) (i : Int) := x i && !y i
def born (x y : Row) (i : Int) := !x i && y i
def quiet (x y : Row) (i : Int) := !x i && !y i

/-- Start of a black run. -/
def start (x : Row) (i : Int) := !x (i-1) && x i

/-- A single white gap, counted at the middle of 101. -/
def gap (x : Row) (i : Int) := x (i-1) && !x i && x (i+1)

/-- Birth to the left of a run, with parent 001. -/
def bornLeft (x : Row) (i : Int) := !x (i-1) && !x i && x (i+1)

/-- Birth to the right of a run, with parent 100. -/
def bornRight (x : Row) (i : Int) := x (i-1) && !x i && !x (i+1)

/-- All activity is strictly inside the measured interval on the parent row. -/
def Padded (x : Row) (a : Int) (n : Nat) : Prop :=
  ∀ i : Int, i ≤ a ∨ a+n-1 ≤ i → x i = false

theorem child_support {x : Row} {a : Int} {n : Nat} (h : Padded x a n)
    (i : Int) (out : i < a ∨ a+n ≤ i) : child x i = false := by
  unfold child
  rw [h (i-1) (by omega),h i (by omega),h (i+1) (by omega)]
  rfl

theorem events (x y : Row) (a : Int) (n : Nat) :
    count (lived x y) a n + count (died x y) a n = count x a n ∧
    count (lived x y) a n + count (born x y) a n = count y a n ∧
    count x a n + count (born x y) a n + count (quiet x y) a n = n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    simp only [count,lived,died,born,quiet]
    cases x (a+n) <;> cases y (a+n) <;> simp [bit] <;> omega

theorem survives (x : Row) (i : Int) : lived x (child x) i = start x i := by
  unfold lived child start
  cases x (i-1) <;> cases x i <;> cases x (i+1) <;> rfl

theorem birth_split (x : Row) (a : Int) (n : Nat) :
    count (born x (child x)) a n = count (bornLeft x) a n + count (bornRight x) a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e (i : Int) : bit (born x (child x) i) = bit (bornLeft x i) + bit (bornRight x i) := by
      unfold born child bornLeft bornRight
      cases x (i-1) <;> cases x i <;> cases x (i+1) <;> rfl
    simp only [count,e]
    omega

/-- The number of 001 and 101 parents equals the number of run starts one site
to the right. The endpoint correction allows either edge to cut a run. -/
theorem left_balance (x : Row) (a : Int) (n : Nat) :
    count (bornLeft x) a n + count (gap x) a n + bit (start x a) =
      count (start x) a n + bit (start x (a+n)) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have e (i : Int) : bit (bornLeft x i) + bit (gap x i) = bit (start x (i+1)) := by
      unfold bornLeft gap start
      rw [show i+1-1 = i by omega]
      cases x (i-1) <;> cases x i <;> cases x (i+1) <;> rfl
    simp only [count]
    rw [show a+↑(n+1) = a+n+1 by omega]
    have := e (a+n)
    omega

/-- The number of 100 and 101 parents counts ends of runs. Keep the net
difference in colour across the interval for the comparison with starts. -/
theorem right_balance (x : Row) (a : Int) (n : Nat) :
    count (bornRight x) a n + count (gap x) a n + bit (x (a+n-1)) =
      count (start x) a n + bit (x (a-1)) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have e (i : Int) : bit (bornRight x i) + bit (gap x i) + bit (x i) =
        bit (start x i) + bit (x (i-1)) := by
      unfold bornRight gap start
      cases x (i-1) <;> cases x i <;> cases x (i+1) <;> rfl
    simp only [count]
    rw [show a+↑(n+1)-1 = a+n by omega]
    have := e (a+n)
    omega

/-- Counts with losses moved to the left to avoid truncated subtraction. -/
def Census (x y : Row) (a : Int) (n : Nat) : Prop :=
  count (lived x y) a n = count (start x) a n ∧
  count (died x y) a n + count (start x) a n = count x a n ∧
  count (bornLeft x) a n + count (gap x) a n = count (start x) a n ∧
  count (bornRight x) a n + count (gap x) a n = count (start x) a n ∧
  count (born x y) a n + 2 * count (gap x) a n = 2 * count (start x) a n ∧
  count y a n + 2 * count (gap x) a n = 3 * count (start x) a n ∧
  count x a n + count (born x y) a n + count (quiet x y) a n = n

theorem census {x : Row} {a : Int} {n : Nat} (h : Padded x a n) :
    Census x (child x) a n := by
  have s : lived x (child x) = start x := funext (survives x)
  have e := events x (child x) a n
  have b := birth_split x a n
  have l := left_balance x a n
  have r := right_balance x a n
  have wa : start x a = false := by simp [start,h a (by omega)]
  have wb : start x (a+n) = false := by simp [start,h (a+n) (by omega)]
  rw [wa,wb] at l
  rw [h (a-1) (by omega),h (a+n-1) (by omega)] at r
  simp only [bit, Bool.false_eq_true, ite_false] at l r
  rw [s] at e
  unfold Census
  rw [s]
  omega

private theorem east_white : ∀ t : Nat, ∀ p : Int, (t : Int) < p → cell t p = false
  | 0, p, hp => by simp [cell,show p ≠ 0 by omega]
  | t+1, p, hp => by
    rw [cell,east_white t _ (by omega),east_white t _ (by omega),east_white t _ (by omega)]
    rfl

theorem seed_padded (t : Nat) : Padded (cell t) (-(t : Int)-1) (2*t+3) := by
  intro i out
  rcases out with l|r
  · exact cell_eq_false_of_lt t i (by omega)
  · exact east_white t i (by omega)

/-- Count tick t to tick t+1 from the single black seed, including both new edges. -/
theorem seed_census (t : Nat) : Census (cell t) (cell (t+1)) (-(t : Int)-1) (2*t+3) := by
  exact census (seed_padded t)

end Ruliology.CellularAutomata.Rule30Census
