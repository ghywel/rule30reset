module
public import Displacements

/-!
# Rule 30 reflects the walk of whites minus blacks

Read a row from west to east. `Rule30Spacing.level` is the walk that steps up for a white and down
for a black. A black cell's displacement from black-first alternation is the walk just before it
(`Rule30Spacing.blackAt`). A white cell's is minus the walk minus one (`Rule30Spacing.whiteAt`).

Each cell of the child comes from the cell one site west of it. It has the opposite colour, unless
that parent cell is followed by two whites, when it keeps its colour (`flip`). Summing, the child's
walk read one site east is the parent's walk reflected, plus twice the balance of kept whites over
kept blacks (`reflect`). So each black of the child carries the displacement of the cell it came
from, reflected, plus that balance (`from_white`, `from_black`), and it comes from one of those two
kinds of cell (`origin`). Over two ticks the reflections cancel (`twice`). On the single seed the
same law gives the displacements measured from each row's own west edge (`seed_white`,
`seed_black`) and, over whole rows, the population law (`seed`).
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Reflection
open Rule30Jen Rule30Census Rule30Spacing

/-- Cell `i` is followed by two whites. -/
def kept (x : Row) (i : Int) : Bool := !x (i+1) && !x (i+2)

def keptWhite (x : Row) (i : Int) : Bool := !x i && kept x i
def keptBlack (x : Row) (i : Int) : Bool := x i && kept x i

/-- Kept whites minus kept blacks among the `n` cells from `a`. -/
def balance (x : Row) (a : Int) (n : Nat) : Int :=
  (count (keptWhite x) a n : Int) - count (keptBlack x) a n

/-- Each cell moves one site east and changes colour, unless two whites lie just east of it. -/
theorem flip (x : Row) (i : Int) : child x (i+1) = if kept x i then x i else !x i := by
  unfold child kept
  simp only [show i+1-1 = i by omega, show i+1+1 = i+2 by omega]
  unfold rule
  cases x i <;> cases x (i+1) <;> cases x (i+2) <;> decide

/-- Counting form of `flip`: each parent cell gives exactly one of a child black, a parent black,
or a kept white, and a kept black gives two. -/
private theorem flip_count (x : Row) (a : Int) (n : Nat) :
    count (child x) (a+1) n + count x a n + count (keptWhite x) a n =
      n + count (keptBlack x) a n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have e : bit (child x (a+1+n)) + bit (x (a+n)) + bit (keptWhite x (a+n)) =
        1 + bit (keptBlack x (a+n)) := by
      rw [show a+1+(n : Int) = a+n+1 by omega, flip]
      unfold keptWhite keptBlack
      cases x (a+n) <;> cases kept x (a+n) <;> rfl
    simp only [count]
    omega

/-- The child's walk, read one site east, is the parent's walk reflected, plus twice the kept
balance. -/
theorem reflect (x : Row) (a : Int) (n : Nat) :
    level (child x) (a+1) n = -level x a n + 2 * balance x a n := by
  have h := flip_count x a n
  unfold level balance
  omega

/-- Every black of the child comes from a parent white not followed by two whites,
or from a parent black followed by two whites. -/
theorem origin (x : Row) (a : Int) (j : Nat) :
    child x (a+1+j) = true ↔
      (x (a+j) = false ∧ kept x (a+j) = false) ∨ (x (a+j) = true ∧ kept x (a+j) = true) := by
  rw [show a+1+(j : Int) = a+j+1 by omega, flip]
  cases x (a+j) <;> cases kept x (a+j) <;> simp

/-- A child black from a parent white has that white's displacement plus one,
plus twice the kept balance to its west. -/
theorem from_white {x : Row} {a e : Int} {j : Nat} (w : whiteAt x a e j = true)
    (b : child x (a+1+j) = true) :
    blackAt (child x) (a+1) (e + 1 + 2 * balance x a j) j = true := by
  have r := reflect x a j
  unfold whiteAt at w
  unfold blackAt
  unfold level at r
  rw [b]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at w
  simp only [Bool.true_and, decide_eq_true_eq]
  omega

/-- A child black from a parent black: that black was followed by two whites, and the child's
displacement is the parent's reflected, plus twice the kept balance to its west. -/
theorem from_black {x : Row} {a d : Int} {j : Nat} (h : blackAt x a d j = true)
    (b : child x (a+1+j) = true) :
    kept x (a+j) = true ∧ blackAt (child x) (a+1) (-d + 2 * balance x a j) j = true := by
  have r := reflect x a j
  have o := (origin x a j).mp b
  unfold blackAt at h ⊢
  unfold level at r
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, ?_⟩
  · rcases o with ⟨w, _⟩ | ⟨_, k⟩
    · rw [h.1] at w; exact absurd w (by decide)
    · exact k
  · rw [b]
    simp only [Bool.true_and, decide_eq_true_eq]
    omega

/-- Over two ticks the reflections cancel. Read two sites east, the walk changes only by twice
the change in the kept balance. -/
theorem twice (x : Row) (a : Int) (n : Nat) :
    level (child (child x)) (a+2) n =
      level x a n + 2 * (balance (child x) (a+1) n - balance x a n) := by
  have h1 := reflect x a n
  have h2 := reflect (child x) (a+1) n
  rw [show a+1+1 = a+2 by omega] at h2
  omega

private theorem count_cons (p : Row) (a : Int) (n : Nat) :
    count p a (n+1) = bit (p a) + count p (a+1) n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count, ih, count, show a+1+(n : Int) = a+↑(n+1) by omega]
    omega

private theorem front (t q : Nat) (p : Row) (h1 : p (-(t : Int)-2) = false)
    (h2 : p (-(t : Int)-1) = false) :
    count p (-(t : Int)-2) (q+2) = count p (-(t : Int)) q := by
  rw [count_cons, count_cons, show -(t : Int)-2+1 = -(t : Int)-1 by omega,
    show -(t : Int)-1+1 = -(t : Int) by omega, h1, h2]
  simp [bit]

private theorem padded_kept (t : Nat) :
    kept (cell t) (-(t : Int)-2) = false ∧ kept (cell t) (-(t : Int)-1) = false := by
  have e := cell_left_edge t
  unfold kept
  rw [show -(t : Int)-2+2 = -(t : Int) by omega, show -(t : Int)-1+1 = -(t : Int) by omega, e]
  simp

private theorem padded_white (t : Nat) :
    cell t (-(t : Int)-2) = false ∧ cell t (-(t : Int)-1) = false :=
  ⟨cell_eq_false_of_lt t _ (by omega), cell_eq_false_of_lt t _ (by omega)⟩

private theorem seed_balance (t q : Nat) :
    balance (cell t) (-(t : Int)-2) (q+2) = balance (cell t) (-(t : Int)) q := by
  have k := padded_kept t
  have w := padded_white t
  unfold balance
  rw [front t q (keptWhite (cell t)) (by simp [keptWhite, k.1]) (by simp [keptWhite, k.2]),
    front t q (keptBlack (cell t)) (by simp [keptBlack, w.1]) (by simp [keptBlack, w.2])]

private theorem seed_count (t q : Nat) :
    count (cell t) (-(t : Int)-2) (q+2) = count (cell t) (-(t : Int)) q :=
  front t q (cell t) (padded_white t).1 (padded_white t).2

/-- The reflection on the single seed, with each row's walk read from its own west edge. -/
private theorem seed_level (t q : Nat) :
    level (cell (t+1)) (-((t+1 : Nat) : Int)) (q+2) =
      -(level (cell t) (-(t : Int)) q + 2) + 2 * balance (cell t) (-(t : Int)) q := by
  have r := reflect (cell t) (-(t : Int)-2) (q+2)
  rw [seed_balance, show -(t : Int)-2+1 = -((t+1 : Nat) : Int) by omega] at r
  change level (cell (t+1)) _ _ = _ at r
  have c := seed_count t q
  rw [r]
  unfold level
  omega

/-- On the single seed, measured from each row's west edge: a black of row t+1 that comes from a
white of row t with displacement e has displacement e - 1 plus twice the kept balance of row t to
its west. -/
theorem seed_white {t q : Nat} {e : Int} (w : whiteAt (cell t) (-(t : Int)) e q = true)
    (b : cell (t+1) (-(t : Int)+1+q) = true) :
    blackAt (cell (t+1)) (-((t+1 : Nat) : Int)) (e - 1 + 2 * balance (cell t) (-(t : Int)) q) (q+2)
      = true := by
  have r := seed_level t q
  unfold whiteAt at w
  unfold blackAt
  unfold level at r
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at w
  rw [show -((t+1 : Nat) : Int) + ((q+2 : Nat) : Int) = -(t : Int)+1+q by omega, b]
  simp only [Bool.true_and, decide_eq_true_eq]
  omega

/-- On the single seed, measured from each row's west edge: a black of row t+1 that comes from a
black of row t with displacement d has displacement -d - 2 plus twice the kept balance of row t to
its west. -/
theorem seed_black {t q : Nat} {d : Int} (h : blackAt (cell t) (-(t : Int)) d q = true)
    (b : cell (t+1) (-(t : Int)+1+q) = true) :
    blackAt (cell (t+1)) (-((t+1 : Nat) : Int)) (-d - 2 + 2 * balance (cell t) (-(t : Int)) q) (q+2)
      = true := by
  have r := seed_level t q
  unfold blackAt at h ⊢
  unfold level at r
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rw [show -((t+1 : Nat) : Int) + ((q+2 : Nat) : Int) = -(t : Int)+1+q by omega, b]
  simp only [Bool.true_and, decide_eq_true_eq]
  omega

/-- On the single seed, with two whites written in front of row t, the populations of rows t and t+1
satisfy B(t) + B(t+1) + (kept whites) = 2t + 3 + (kept blacks). The excess is reflected every tick. -/
theorem seed (t : Nat) :
    count (cell t) (-(t : Int)-2) (2*t+3) + count (cell (t+1)) (-(t : Int)-1) (2*t+3)
      + count (keptWhite (cell t)) (-(t : Int)-2) (2*t+3)
      = 2*t+3 + count (keptBlack (cell t)) (-(t : Int)-2) (2*t+3) := by
  have r := reflect (cell t) (-(t : Int)-2) (2*t+3)
  rw [show -(t : Int)-2+1 = -(t : Int)-1 by omega] at r
  change level (cell (t+1)) _ _ = _ at r
  unfold level balance at r
  omega

end Ruliology.CellularAutomata.Rule30Reflection
