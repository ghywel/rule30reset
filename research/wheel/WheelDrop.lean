module

public import Ruliology.CellularAutomata.Rule30ResetSwapCore

/-!
R243. A loss of the latest discrepancy in the sideways scan costs a black
cell in each starting row. The two traces can be arbitrary.

Use the kit's one-based depths for `seed u`. The starting-row bit with
zero-based index i is `seed u (i+1)`. At scan index j the kit pair `side u j`
holds depths j and j+1. The first member at index 0 is the white wall.
-/
@[expose] public section
namespace WheelDrop

open Ruliology.CellularAutomata.Rule30ZeroBoundary
open Ruliology.CellularAutomata.Rule30ResetSwap

/-- The last discrepancy in the pair of columns is at tick t.
Its bit length in the packed difference is t+1. -/
def Last (u v : Trace) (j t : Nat) : Prop :=
  side u j t ≠ side v j t ∧ ∀ s > t, side u j s = side v j s

/-- A drop of any size, including complete erasure. -/
def Drop (u v : Trace) (j t : Nat) : Prop :=
  Last u v j t ∧ side u (j+1) t = side v (j+1) t

private theorem mask {x y : Bool × Bool} {r : Bool}
    (diff : x ≠ y)
    (eq : (x.2, xor r (x.2 || x.1)) = (y.2, xor r (y.2 || y.1))) :
    x.2 = true ∧ y.2 = true := by
  revert diff eq
  cases x with | mk a b =>
    cases y with | mk c d =>
      cases a <;> cases b <;> cases c <;> cases d <;> cases r <;> decide

/-- The shared column must be black. Two white middle cells would let
the previous difference pass unchanged to the next column. -/
theorem drop_black {u v : Trace} {j t : Nat} (h : Drop u v j t) :
    (side u j t).2 = true ∧ (side v j t).2 = true := by
  obtain ⟨⟨diff, above⟩, eq⟩ := h
  rw [side_succ, side_succ, above (t+1) (by omega)] at eq
  exact mask diff eq

private theorem ancestor (L : Trace) (t k : Nat) (h : zrow L t k = true) :
    ∃ i, k ≤ i+1+t ∧ i+1 ≤ k+t ∧ L (i+1) = true := by
  induction t generalizing k with
  | zero =>
    cases k with
    | zero => simp [zrow_wall] at h
    | succ k => exact ⟨k, by omega, by omega, h⟩
  | succ t ih =>
    cases k with
    | zero => simp [zrow_wall] at h
    | succ k =>
      obtain ⟨p, lo, hi, hp⟩ :
          ∃ p, k ≤ p ∧ p ≤ k+2 ∧ zrow L t p = true := by
        apply Classical.byContradiction
        intro hn
        have white (p : Nat) (a : k ≤ p) (b : p ≤ k+2) : zrow L t p = false := by
          cases e : zrow L t p with
          | false => rfl
          | true => exact False.elim (hn ⟨p, a, b, e⟩)
        rw [zrow_succ, white (k+2) (by omega) (by omega),
            white (k+1) (by omega) (by omega), white k (by omega) (by omega)] at h
        contradiction
      obtain ⟨i, l, r, black⟩ := ih p hp
      exact ⟨i, by omega, by omega, black⟩

/-- A black bit in the closed initial interval [j-t, j+t], indexed from zero. -/
def Hit (u : Trace) (j t : Nat) : Prop :=
  ∃ i, j ≤ i+t ∧ i ≤ j+t ∧ seed u (i+1) = true

theorem hit_of_black (u : Trace) (j t : Nat) (h : (side u j t).2 = true) :
    Hit u j t := by
  have hb : zrow (seed u) t (j+1) = true := (realizes u t (j+1)).trans h
  obtain ⟨i, l, r, b⟩ := ancestor _ _ _ hb
  exact ⟨i, by omega, by omega, b⟩

theorem drop_hits {u v : Trace} {j t : Nat} (h : Drop u v j t) :
    Hit u j t ∧ Hit v j t :=
  ⟨hit_of_black u j t (drop_black h).1, hit_of_black v j t (drop_black h).2⟩

/-- With zero-based top w and old discrepancy bit length m=t+1,
every drop forces j+1 ≤ w+m. -/
theorem drop_bound {u v : Trace} {j t w : Nat} (h : Drop u v j t)
    (white : ∀ i > w, seed u (i+1) = false) : j ≤ w+t := by
  obtain ⟨i, lo, _, black⟩ := (drop_hits h).1
  have hi : i ≤ w := by
    apply Nat.le_of_not_gt
    intro lt
    rw [white i lt] at black
    contradiction
  omega

/-- Beyond the possible support at tick t the latest discrepancy is
permanent in the sideways scan. -/
theorem last_forever {u v : Trace} {j t w : Nat} (h : Last u v j t)
    (white : ∀ i > w, seed u (i+1) = false) (out : w+t < j) :
    ∀ d, Last u v (j+d) t := by
  intro d
  induction d with
  | zero => exact h
  | succ d ih =>
    constructor
    · intro eq
      have hd : Drop u v (j+d) t := ⟨ih, eq⟩
      have := drop_bound hd white
      omega
    · intro s hs
      rw [show j + (d+1) = (j+d)+1 by omega, side_succ, side_succ,
          ih.2 s hs, ih.2 (s+1) (by omega)]

end WheelDrop
