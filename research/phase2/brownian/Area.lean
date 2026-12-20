module
public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization

/-!
# The area change when the eastern column is advanced by one tick

Take cumulative walks with black +1 and white −1. The change in their signed
polygonal area is exactly an imbalance, an endpoint contribution and the
count of spatial 101s. Every identity holds on every initial row.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Area
open Rule30Jen Rule30Realization

def total (x : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => total x n + x n

def advance (x : Nat → Int) (t : Nat) := x (t+1)

/-- Twice the area, positive counterclockwise. Close by a chord to the origin. -/
def twiceArea (x y : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => twiceArea x y n + total x n * y n - x n * total y n

theorem advance_total (y : Nat → Int) (n : Nat) :
    total (advance y) n = total y n + y n - y 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih,total,advance]
    omega

/-- A discrete integration by parts, with no assumptions on the increments. -/
theorem area_shift (x y : Nat → Int) (n : Nat) :
    twiceArea x y n - twiceArea x (advance y) n + total x n * (y n + y 0) =
      total (fun t => x t * (y t + y (t+1))) n := by
  induction n with
  | zero => simp [twiceArea,total]
  | succ n ih =>
    rw [twiceArea,twiceArea,advance_total,advance,total,total]
    simp only [Int.mul_add,Int.add_mul,Int.mul_sub] at ih ⊢
    omega

def digit (b : Bool) : Int := if b then 1 else 0
def spin (b : Bool) : Int := if b then 1 else -1

/-- The 101 mark is attached to the western site of the triple. -/
theorem local_mark (a b c : Bool) :
    spin a * (spin b + spin (rule a b c)) =
      2 * (1 - digit b - digit (rule a b c) - 2 * digit (a && !b && c)) := by
  cases a <;> cases b <;> cases c <;> decide

def walk (r : Int → Bool) (i : Int) (t : Nat) : Int := spin (evol r t i)
def colour (r : Int → Bool) (i : Int) (t : Nat) : Int := digit (evol r t i)
def mark (r : Int → Bool) (i : Int) (t : Nat) : Int :=
  digit (evol r t i && !evol r t (i+1) && evol r t (i+2))

theorem mark_tick (r : Int → Bool) (i : Int) (t : Nat) :
    walk r i t * (walk r (i+1) t + walk r (i+1) (t+1)) =
      2 * (1 - colour r (i+1) t - colour r (i+1) (t+1) - 2 * mark r i t) := by
  unfold walk colour mark
  rw [evol,show i+1-1=i by omega,show i+1+1=i+2 by omega]
  exact local_mark _ _ _

theorem mark_total (r : Int → Bool) (i : Int) (n : Nat) :
    total (fun t => walk r i t * (walk r (i+1) t + walk r (i+1) (t+1))) n =
      2 * (↑n - 2 * total (colour r (i+1)) n - 2 * total (mark r i) n +
        colour r (i+1) 0 - colour r (i+1) n) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, ih, mark_tick, total, total]
    omega

/-- A finite identity for unshifted area minus aligned area, with the boundary
term moved to the left. The eastern colour count and 101 count use ticks 0 to n−1. -/
theorem area_101 (r : Int → Bool) (i : Int) (n : Nat) :
    twiceArea (walk r i) (walk r (i+1)) n -
      twiceArea (walk r i) (advance (walk r (i+1))) n +
      total (walk r i) n * (walk r (i+1) n + walk r (i+1) 0) =
      2 * (↑n - 2 * total (colour r (i+1)) n - 2 * total (mark r i) n +
        colour r (i+1) 0 - colour r (i+1) n) := by
  rw [area_shift,mark_total]

private theorem marked {r : Int → Bool} {i : Int} {t : Nat} :
    mark r i t = 1 ↔
      evol r t i = true ∧ evol r t (i+1) = false ∧ evol r t (i+2) = true := by
  unfold mark digit
  cases evol r t i <;> cases evol r t (i+1) <;> cases evol r t (i+2) <;> decide

/-- Once a 101 disappears from a fixed location, at least three consecutive
ticks are unmarked. In particular neither 101 nor 1001 can occur in this
one site's temporal mark record. -/
theorem no_isolated_gap {r : Int → Bool} {i : Int} {t : Nat}
    (hit : mark r i t = 1) (lost : mark r i (t+1) ≠ 1) :
    mark r i (t+2) ≠ 1 ∧ mark r i (t+3) ≠ 1 := by
  obtain ⟨a,b,c⟩ := marked.mp hit
  have b1 : evol r (t+1) (i+1) = false := by
    rw [evol,show i+1-1=i by omega,show i+1+1=i+2 by omega,a,b,c]
    rfl
  have c1 : evol r (t+1) (i+2) = true := by
    rw [evol,show i+2-1=i+1 by omega,b,c]
    rfl
  have a1 : evol r (t+1) i = false :=
    Bool.eq_false_iff.mpr (fun e => lost (marked.mpr ⟨e,b1,c1⟩))
  have b2 : evol r (t+2) (i+1) = true := by
    rw [evol,show i+1-1=i by omega,show i+1+1=i+2 by omega,a1,b1,c1]
    rfl
  have c2 : evol r (t+2) (i+2) = true := by
    rw [evol,show i+2-1=i+1 by omega,b1,c1]
    rfl
  have c3 : evol r (t+3) (i+2) = false := by
    rw [evol,show i+2-1=i+1 by omega,b2,c2]
    rfl
  exact ⟨fun h => Bool.false_ne_true ((marked.mp h).2.1.symm.trans b2),
         fun h => Bool.false_ne_true (c3.symm.trans (marked.mp h).2.2)⟩

end Ruliology.CellularAutomata.Rule30Area

namespace Ruliology.CellularAutomata.Rule30Film
open Rule30Jen

/-- Legal transition on three sites, allowing arbitrary exterior bits.
The western output can always be fitted by the missing western input. -/
def step (a b c u v w : Bool) : Prop :=
  (∃ y, u = rule y a b) ∧ v = rule a b c ∧ ∃ z, w = rule b c z

/-- An 01 at the east end persists if both directions fit. -/
theorem persist (b c v w z q : Bool) (f : w = rule b c z)
    (g : c = rule v w q) : (!b && c) = (!v && w) := by
  revert f g
  cases b <;> cases c <;> cases v <;> cases w <;> cases z <;> cases q <;> decide

theorem both {a b c u v w : Bool} (f : step a b c u v w)
    (g : step u v w a b c) : a = u := by
  obtain ⟨_, h, z, hz⟩ := f
  obtain ⟨_, k, q, hq⟩ := g
  have p := persist b c v w z q hz hq
  clear hz hq
  revert h k p
  cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> cases w <;> decide

def reverseFits (i : Int) (t : Nat) : Prop :=
  step (cell (t+1) i) (cell (t+1) (i+1)) (cell (t+1) (i+2))
    (cell t i) (cell t (i+1)) (cell t (i+2))

theorem reversible_fixed (i : Int) (t : Nat) (ok : reverseFits i t) :
    cell t i = cell (t+1) i := by
  apply both _ ok
  exact ⟨⟨cell t (i-1), rfl⟩,
    by rw [cell, show i+1-1=i by omega, show i+1+1=i+2 by omega],
    cell t (i+2+1), by rw [cell, show i+2-1=i+1 by omega]⟩

/-- Three fixed adjacent sensors distinguish the direction arbitrarily late
on the single seed, without any probabilistic assumption. -/
theorem cofinal (i : Int) (T : Nat) : ∃ t, T ≤ t ∧ ¬ reverseFits i t := by
  apply Classical.byContradiction
  intro h
  apply Rule30Prize.no_column_eventually_constant i
  refine ⟨T, cell T i, fun t ht => ?_⟩
  have fixed : ∀ k, cell (T+k) i = cell T i := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have ok : reverseFits i (T+k) := Classical.byContradiction (fun e => h ⟨T+k,by omega,e⟩)
      exact (reversible_fixed i (T+k) ok).symm.trans ih
  have r := fixed (t-T)
  rwa [show T+(t-T)=t by omega] at r

end Ruliology.CellularAutomata.Rule30Film
