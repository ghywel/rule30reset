import Ruliology.CellularAutomata.Rule30CheckerboardLock

/-!
# The kit's lock, read forwards (K139)

The kit's `Rule30CheckerboardLock.LockAt a y L` says that `L` is even, `y` is the checkerboard
left of `L`, and the differences from the checkerboard at `L, …, L + 9` read `1101101 a a 1`.
The kit proves that every predecessor of a locked row is locked four cells further west
(`lock_pre`, from the eight cases of `lock_table`). This file reads the lock forwards.

* `lock_forward`: if row `t` is locked at `L` with letter `a`, then row `t + 1` is locked at
  `L + 4` with letter `a'` exactly when the five cells of row `t` at `L + 10, …, L + 14` pass
  `fwd a a'`. The checkerboard part of the next row's lock always holds.
* `fwd_table`: `fwd` is the explicit table of eight cases.
* `fwd_counts`: of the 32 values of the five cells, 1 continues `a = 0` to `a' = 0`, 4 continue
  `a = 0` to `a' = 1`, 3 continue `a = 1` to `a' = 0`, and none continue `a = 1` to `a' = 1`.

So on a row whose cells right of a locked front are fair, the lock survives one tick with
probability 5/32 from letter 0 and 3/32 from letter 1. The letter counts `[[1, 4], [3, 0]]` have
eigenvalue 4 on the balanced letter, so with a fair letter each tick costs exactly three bits.
-/

namespace LockForward

open Ruliology.CellularAutomata
open Rule30Jen (rule)
open Rule30Realization (evol)
open Rule30CheckerboardLock (cb cb_even_add cb_nat cb_fixed letter LockAt)

/-- Cells `L, …, L + 14` of a row locked at `L` with letter `a`, then five cells `c0 … c4`. -/
def lockWin (a c0 c1 c2 c3 c4 : Bool) (n : Nat) : Bool :=
  [true, false, false, false, true, true, true, !a, a, false, c0, c1, c2, c3, c4].getD n false

/-- The next row is locked at `L + 4` with letter `a'`, read on the window. -/
def fwd (a a' c0 c1 c2 c3 c4 : Bool) : Bool :=
  (List.range 10).all fun k =>
    rule (lockWin a c0 c1 c2 c3 c4 (k + 3)) (lockWin a c0 c1 c2 c3 c4 (k + 4))
      (lockWin a c0 c1 c2 c3 c4 (k + 5)) == xor (decide (k % 2 = 1)) (letter a' k)

theorem lockWin_pattern : ∀ a c0 c1 c2 c3 c4 : Bool, ∀ n : Nat, n < 10 →
    lockWin a c0 c1 c2 c3 c4 n = xor (decide (n % 2 = 1)) (letter a n) := by decide

theorem step (x : Int → Bool) (t : Nat) (p : Int) :
    evol x (t + 1) p = rule (evol x t (p - 1)) (evol x t p) (evol x t (p + 1)) := rfl

/-- A lock on a finite window: the row is the checkerboard on `[W, L)` and reads the lock's ten
cells at `L, …, L + 9`. The kit's `LockAt a y L` is this for every `W`. -/
def LockOn (a : Bool) (y : Int → Bool) (W L : Int) : Prop :=
  L % 2 = 0 ∧ (∀ i, W ≤ i → i < L → y i = cb i) ∧
    ∀ k : Nat, k < 10 → y (L + k) = xor (cb (L + k)) (letter a k)

/-- **The forward step on a finite window**, for any pair of rows `z = F y`: if `y` is locked
on `[W, L)` with letter `a`, then `z` is locked on `[W + 1, L + 4)` with letter `a'` exactly when
the five cells of `y` at `L + 10, …, L + 14` pass `fwd a a'`. -/
theorem lock_forward_local (y z : Int → Bool) (W L : Int) (a a' c0 c1 c2 c3 c4 : Bool)
    (hWL : W + 2 ≤ L) (hlock : LockOn a y W L)
    (hc : y (L + 10) = c0 ∧ y (L + 11) = c1 ∧ y (L + 12) = c2 ∧ y (L + 13) = c3 ∧
      y (L + 14) = c4)
    (hz : ∀ i, z i = rule (y (i - 1)) (y i) (y (i + 1))) :
    LockOn a' z (W + 1) (L + 4) ↔ fwd a a' c0 c1 c2 c3 c4 = true := by
  obtain ⟨hL, hleft, hpat⟩ := hlock
  obtain ⟨h10, h11, h12, h13, h14⟩ := hc
  have hy : ∀ n : Nat, n < 15 → y (L + n) = lockWin a c0 c1 c2 c3 c4 n := by
    intro n hn
    by_cases hn10 : n < 10
    · rw [hpat n hn10, cb_even_add L hL, cb_nat, lockWin_pattern _ _ _ _ _ _ n hn10]
    · have : n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · exact h10
      · exact h11
      · exact h12
      · exact h13
      · exact h14
  have hz' : ∀ k : Nat, k < 10 → z (L + 4 + k) =
      rule (lockWin a c0 c1 c2 c3 c4 (k + 3)) (lockWin a c0 c1 c2 c3 c4 (k + 4))
        (lockWin a c0 c1 c2 c3 c4 (k + 5)) := by
    intro k hk
    rw [hz, show L + 4 + (k : Int) + 1 = L + ((k + 5 : Nat) : Int) by omega,
      show L + 4 + (k : Int) - 1 = L + ((k + 3 : Nat) : Int) by omega,
      show L + 4 + (k : Int) = L + ((k + 4 : Nat) : Int) by omega,
      hy (k + 3) (by omega), hy (k + 4) (by omega), hy (k + 5) (by omega)]
  have cbL : ∀ k : Int, cb (L + k) = cb k := cb_even_add L hL
  have hcb : ∀ i, W + 1 ≤ i → i < L + 4 → z i = cb i := by
    intro i hWi hi
    rw [hz]
    by_cases hlt : i < L - 1
    · rw [hleft (i - 1) (by omega) (by omega), hleft i (by omega) (by omega),
        hleft (i + 1) (by omega) (by omega), cb_fixed]
    · have ym2 : y (L - 2) = false := by
        rw [hleft _ (by omega) (by omega), show L - 2 = L + (-2) by omega, cbL]; decide
      have ym1 : y (L - 1) = true := by
        rw [hleft _ (by omega) (by omega), show L - 1 = L + (-1) by omega, cbL]; decide
      have w : ∀ n : Nat, n < 5 → y (L + n) = lockWin a c0 c1 c2 c3 c4 n := fun n hn =>
        hy n (by omega)
      have y0 : y L = true := by simpa [lockWin] using w 0 (by omega)
      have y1 : y (L + 1) = false := by simpa [lockWin] using w 1 (by omega)
      have y2 : y (L + 2) = false := by simpa [lockWin] using w 2 (by omega)
      have y3 : y (L + 3) = false := by simpa [lockWin] using w 3 (by omega)
      have y4 : y (L + 4) = true := by simpa [lockWin] using w 4 (by omega)
      have hcases : i = L - 1 ∨ i = L ∨ i = L + 1 ∨ i = L + 2 ∨ i = L + 3 := by omega
      rcases hcases with h | h | h | h | h <;> rw [h]
      · rw [show L - 1 - 1 = L - 2 by omega, show L - 1 + 1 = L by omega, ym2, ym1, y0,
          show L - 1 = L + (-1) by omega, cbL]; decide
      · rw [ym1, y0, y1, show L = L + 0 by omega, cbL]; decide
      · rw [show L + 1 - 1 = L by omega, show L + 1 + 1 = L + 2 by omega, y0, y1, y2, cbL]
        decide
      · rw [show L + 2 - 1 = L + 1 by omega, show L + 2 + 1 = L + 3 by omega, y1, y2, y3, cbL]
        decide
      · rw [show L + 3 - 1 = L + 2 by omega, show L + 3 + 1 = L + 4 by omega, y2, y3, y4, cbL]
        decide
  have cb4 : ∀ k : Nat, cb (L + 4 + (k : Int)) = decide (k % 2 = 1) := by
    intro k
    rw [cb_even_add (L + 4) (by omega), cb_nat]
  constructor
  · rintro ⟨_, _, hpat'⟩
    unfold fwd
    rw [List.all_eq_true]
    intro k hk
    rw [List.mem_range] at hk
    have h := hpat' k hk
    rw [hz' k hk, cb4] at h
    rw [h]
    simp
  · intro hf
    refine ⟨by omega, hcb, ?_⟩
    intro k hk
    unfold fwd at hf
    rw [List.all_eq_true] at hf
    have h := hf k (List.mem_range.mpr hk)
    rw [hz' k hk, cb4]
    simpa using h

theorem lockAt_iff (a : Bool) (y : Int → Bool) (L : Int) :
    LockAt a y L ↔ ∀ W, LockOn a y W L := by
  constructor
  · rintro ⟨hL, hleft, hpat⟩ W
    exact ⟨hL, fun i _ hi => hleft i hi, hpat⟩
  · intro h
    obtain ⟨hL, _, hpat⟩ := h 0
    exact ⟨hL, fun i hi => (h i).2.1 i (Int.le_refl i) hi, hpat⟩

/-- The forward step for the kit's lock, on any pair of rows `z = F y`. -/
theorem lock_forward_core (y z : Int → Bool) (L : Int) (a a' : Bool)
    (h : LockAt a y L) (hz : ∀ i, z i = rule (y (i - 1)) (y i) (y (i + 1))) :
    LockAt a' z (L + 4) ↔
      fwd a a' (y (L + 10)) (y (L + 11)) (y (L + 12)) (y (L + 13)) (y (L + 14)) = true := by
  have hloc : ∀ W, W + 2 ≤ L → (LockOn a' z (W + 1) (L + 4) ↔
      fwd a a' (y (L + 10)) (y (L + 11)) (y (L + 12)) (y (L + 13)) (y (L + 14)) = true) :=
    fun W hW => lock_forward_local y z W L a a' _ _ _ _ _ hW ((lockAt_iff a y L).1 h W)
      ⟨rfl, rfl, rfl, rfl, rfl⟩ hz
  constructor
  · intro hz'
    exact (hloc (L - 2) (by omega)).1 ((lockAt_iff a' z (L + 4)).1 hz' (L - 2 + 1))
  · intro hf
    rw [lockAt_iff]
    intro V
    by_cases hV : V ≤ L - 1
    · have h1 := (hloc (V - 1) (by omega)).2 hf
      rw [show V - 1 + 1 = V by omega] at h1
      exact h1
    · have h1 := (hloc (L - 2) (by omega)).2 hf
      exact ⟨h1.1, fun i hVi hi => h1.2.1 i (by omega) hi, h1.2.2⟩

/-- **The kit's lock, one tick forwards.** If row `t` is locked at `L` with letter `a`, row
`t + 1` is locked at `L + 4` with letter `a'` exactly when the five cells of row `t` at
`L + 10, …, L + 14` pass `fwd a a'`. -/
theorem lock_forward (x : Int → Bool) (t : Nat) (L : Int) (a a' : Bool)
    (h : LockAt a (evol x t) L) :
    LockAt a' (evol x (t + 1)) (L + 4) ↔
      fwd a a' (evol x t (L + 10)) (evol x t (L + 11)) (evol x t (L + 12))
        (evol x t (L + 13)) (evol x t (L + 14)) = true :=
  lock_forward_core (evol x t) (evol x (t + 1)) L a a' h (step x t)

/-- **The same on a finite window and at any offset `s`**, for stripes of either parity: the
row is read from cell `s`, so `L + s` is the first cell of the lock. Rule 30 commutes with
shifts, so nothing else changes. -/
theorem lock_forward_shift (x : Int → Bool) (t : Nat) (s W L : Int) (a a' : Bool)
    (hWL : W + 2 ≤ L) (h : LockOn a (fun i => evol x t (i + s)) W L) :
    LockOn a' (fun i => evol x (t + 1) (i + s)) (W + 1) (L + 4) ↔
      fwd a a' (evol x t (L + 10 + s)) (evol x t (L + 11 + s)) (evol x t (L + 12 + s))
        (evol x t (L + 13 + s)) (evol x t (L + 14 + s)) = true :=
  lock_forward_local (fun i => evol x t (i + s)) (fun i => evol x (t + 1) (i + s)) W L a a'
    _ _ _ _ _ hWL h ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun i => by
      show evol x (t + 1) (i + s) = rule (evol x t (i - 1 + s)) (evol x t (i + s))
        (evol x t (i + 1 + s))
      rw [step, show i - 1 + s = i + s - 1 by omega, show i + 1 + s = i + s + 1 by omega])

/-- The eight cases, explicitly: letter, next letter, then the cells `L + 10, …, L + 14`. -/
def table : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool
  | false, false, true, false, false, false, false => true
  | false, true, true, true, false, false, false => true
  | false, true, true, false, true, true, false => true
  | false, true, true, false, true, false, true => true
  | false, true, true, false, true, true, true => true
  | true, false, false, true, true, true, false => true
  | true, false, false, true, true, false, true => true
  | true, false, false, true, true, true, true => true
  | _, _, _, _, _, _, _ => false

theorem fwd_table : ∀ a a' c0 c1 c2 c3 c4 : Bool,
    fwd a a' c0 c1 c2 c3 c4 = table a a' c0 c1 c2 c3 c4 := by decide

/-- The five cells as the bits of `e < 32`. -/
def cells (a a' : Bool) (e : Nat) : Bool :=
  fwd a a' (e.testBit 0) (e.testBit 1) (e.testBit 2) (e.testBit 3) (e.testBit 4)

/-- **The counts:** from letter 0, one value continues to letter 0 and four to letter 1; from
letter 1, three continue to letter 0 and none to letter 1. -/
theorem fwd_counts :
    ((List.range 32).filter (cells false false)).length = 1 ∧
    ((List.range 32).filter (cells false true)).length = 4 ∧
    ((List.range 32).filter (cells true false)).length = 3 ∧
    ((List.range 32).filter (cells true true)).length = 0 := by decide

end LockForward
