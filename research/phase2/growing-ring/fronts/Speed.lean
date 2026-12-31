module

public import Ruliology.CellularAutomata.Rule30CheckerboardPerturbationCones

/-!
# How fast the checkerboard can advance

A row that is the checkerboard to the left has a front: the first pair of cells, counted from an
even cell, that is not white, black. One tick moves the front 0, 2 or 4 cells to the right.
`Rule30CheckerboardLock` describes fronts that move four cells at every tick of their past, the
locked ones. A front that is not locked stays so and keeps to two cells a tick: in the next `t`
ticks it moves at most `2 t + 4` cells (`front_run`, `mismatch_within`). So `2 t + 6` clean cells
after `t` ticks are a proof that the front was locked at the start (`lock_of_cleared`); for `t = 3`
this is the three-step theorem of `Rule30CheckerboardDynamics`. The bound is attained at
`t = 2, 6, 10, …, 42` (`attained`).

The proof is a credit on three words. A front moves four cells exactly when its row reads `10001`.
Two such moves in a row need a locked word or `1000111011`, and a front that rests on
`1000111011` came from `0000010001`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30CheckerboardFronts

open Rule30Jen (rule)
open Rule30Realization (evol)
open Rule30CheckerboardLock Rule30CheckerboardPerturbationCones

/-- The row `y` is the checkerboard left of the even cell `q`, and not on the pair `q, q + 1`. -/
def FrontAt (y : Int → Bool) (q : Int) : Prop :=
  q % 2 = 0 ∧ (∀ i, i < q → y i = cb i) ∧ ¬ (y q = false ∧ y (q + 1) = true)

/-- Four for `1000111011`, two for any other word beginning `10001`, two for `0000010001`,
nothing otherwise. -/
def word (a b c d e f g h i j : Bool) : Nat :=
  if a && !b && !c && !d && e then (if f && g && !h && i && j then 4 else 2)
  else if !a && !b && !c && !d && !e && f && !g && !h && !i && j then 2 else 0

/-- What a front may still gain on two cells a tick. -/
def credit (y : Int → Bool) (q : Int) : Nat :=
  word (y q) (y (q + 1)) (y (q + 2)) (y (q + 3)) (y (q + 4)) (y (q + 5)) (y (q + 6)) (y (q + 7))
    (y (q + 8)) (y (q + 9))

theorem credit_le (y : Int → Bool) (q : Int) : credit y q ≤ 4 := by
  unfold credit word
  repeat' split
  all_goals omega

private theorem rest : ∀ a b c d e f g h i j k : Bool, ¬ (a = false ∧ b = true) →
    ¬ (rule true a b = false ∧ rule a b c = true) →
    word (rule true a b) (rule a b c) (rule b c d) (rule c d e) (rule d e f) (rule e f g)
      (rule f g h) (rule g h i) (rule h i j) (rule i j k) ≤ word a b c d e f g h i j + 2 := by
  decide +kernel

private theorem two : ∀ d e f g h i j k l m : Bool,
    ¬ (rule false false d = false ∧ rule false d e = true) →
    word (rule false false d) (rule false d e) (rule d e f) (rule e f g) (rule f g h) (rule g h i)
      (rule h i j) (rule i j k) (rule j k l) (rule k l m) ≤ word true false false d e f g h i j := by
  decide +kernel

private theorem four : ∀ f g h i j k l m n o : Bool,
    ¬ (f = true ∧ g = true ∧ h = !i ∧ j = false) →
    word (rule false true f) (rule true f g) (rule f g h) (rule g h i) (rule h i j) (rule i j k)
      (rule j k l) (rule k l m) (rule l m n) (rule m n o) + 2 ≤
        word true false false false true f g h i j := by
  decide +kernel

private theorem opens : ∀ a b c : Bool, ¬ (a = false ∧ b = true) → rule true a b = false →
    rule a b c = true → a = true ∧ b = false ∧ c = false := by decide

private theorem opens_more : ∀ d e : Bool, rule false false d = false → rule false d e = true →
    d = false ∧ e = true := by decide

private theorem cb_even {q : Int} (h : q % 2 = 0) : cb q = false := by simp [cb, h]
private theorem cb_odd {q : Int} (h : q % 2 = 1) : cb q = true := by simp [cb, h]

/-- The ten letters of the lock, in raw cells `1000111` `!i` `i` `0`. -/
private theorem lock_of_word {y : Int → Bool} {q : Int} (f : FrontAt y q) (a : y q = true)
    (b : y (q + 1) = false) (c : y (q + 2) = false) (d : y (q + 3) = false) (e : y (q + 4) = true)
    (g : y (q + 5) = true) (h : y (q + 6) = true) (i : y (q + 7) = !y (q + 8))
    (j : y (q + 9) = false) : Lock y q := by
  refine ⟨y (q + 8), f.1, f.2.1, ?_⟩
  intro k hk
  rw [cb_even_add q f.1]
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
  all_goals simp [cb, letter, *]

/-- One tick. An unlocked front moves 0, 2 or 4 cells and stays unlocked, and what it gains on
two cells is taken from its credit. -/
theorem front_step {y z : Int → Bool} (h : PreAll y z) {q : Int} (f : FrontAt y q)
    (un : ¬ Lock y q) : ∃ j : Nat, FrontAt z (q + j) ∧ ¬ Lock z (q + j) ∧
      credit z (q + j) + j ≤ credit y q + 2 := by
  obtain ⟨ev, left, mis⟩ := f
  have black : y (q - 1) = true := by rw [left _ (by omega), cb_odd (by omega)]
  have clean : ∀ i, i < q → z i = cb i := by
    intro i hi
    by_cases e : i = q - 1
    · subst e
      rw [h, black, left _ (by omega), cb_even (by omega), cb_odd (by omega)]
      simp [rule]
    · rw [h, left _ (by omega), left _ (by omega), left _ (by omega), cb_fixed]
  have still : ∀ j : Nat, FrontAt z (q + j) → (j = 4 → ¬ Lock y q) → ¬ Lock z (q + j) := by
    intro j fz n l
    have b := lock_pre y z _ (h.pre _) l
    have e := (lock_front b).2
    have : ¬ q + j - 4 < q := by
      intro lt
      rw [left _ lt] at e
      revert e
      cases cb (q + j - 4) <;> decide
    have : ¬ q < q + j - 4 := by
      intro lt
      refine mis ⟨?_, ?_⟩
      · rw [(lock_front b).1 _ lt, cb_even ev]
      · have := b.choose_spec.1
        rw [(lock_front b).1 _ (by omega), cb_odd (by omega)]
    exact n (by omega) (by rwa [show q + (j : Int) - 4 = q by omega] at b)
  have c0 : z q = rule true (y q) (y (q + 1)) := by rw [h, black]
  have c : ∀ k : Nat, z (q + (k + 1 : Nat)) = rule (y (q + k)) (y (q + (k + 1 : Nat)))
      (y (q + (k + 2 : Nat))) := by
    intro k
    rw [h, show q + ((k + 1 : Nat) : Int) - 1 = q + k by omega,
      show q + ((k + 1 : Nat) : Int) + 1 = q + ((k + 2 : Nat) : Int) by omega]
  have c1 := c 0
  have c2 := c 1
  have c3 := c 2
  have c4 := c 3
  have c5 := c 4
  have c6 := c 5
  have c7 := c 6
  have c8 := c 7
  have c9 := c 8
  have c10 := c 9
  have c11 := c 10
  have c12 := c 11
  have c13 := c 12
  simp only [Int.add_zero, Nat.zero_add, Nat.reduceAdd, Int.cast_ofNat_Int]
    at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13
  by_cases r0 : z q = false ∧ z (q + 1) = true
  · obtain ⟨ya, yb, yc⟩ := opens _ _ _ mis (c0 ▸ r0.1) (c1 ▸ r0.2)
    rw [yb, yc] at c2
    rw [yc] at c3
    by_cases r2 : z (q + 2) = false ∧ z (q + 3) = true
    · obtain ⟨yd, ye⟩ := opens_more _ _ (c2 ▸ r2.1) (c3 ▸ r2.2)
      have fz : FrontAt z (q + (4 : Nat)) := by
        refine ⟨by omega, ?_, ?_⟩
        · intro i hi
          obtain lt | rfl | rfl | rfl | rfl :
              i < q ∨ i = q ∨ i = q + 1 ∨ i = q + 2 ∨ i = q + 3 := by omega
          · exact clean i lt
          · rw [r0.1, cb_even ev]
          · rw [r0.2, cb_odd (by omega)]
          · rw [r2.1, cb_even (by omega)]
          · rw [r2.2, cb_odd (by omega)]
        · rw [show q + ((4 : Nat) : Int) = q + 4 by omega, c4, yd, ye]
          simp [rule]
      refine ⟨4, fz, still 4 fz (fun _ => un), ?_⟩
      have nl : ¬ (y (q + 5) = true ∧ y (q + 6) = true ∧ y (q + 7) = !y (q + 8) ∧
          y (q + 9) = false) := fun ⟨g, h, i, j⟩ =>
        un (lock_of_word ⟨ev, left, mis⟩ ya yb yc yd ye g h i j)
      have := four _ _ _ _ _ (y (q + 10)) (y (q + 11)) (y (q + 12)) (y (q + 13)) (y (q + 14)) nl
      simp only [credit, Int.cast_ofNat_Int, Int.add_assoc, Int.reduceAdd]
      rw [c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, ya, yb, yc, yd, ye]
      omega
    · have fz : FrontAt z (q + (2 : Nat)) := by
        refine ⟨by omega, ?_, ?_⟩
        · intro i hi
          obtain lt | rfl | rfl : i < q ∨ i = q ∨ i = q + 1 := by omega
          · exact clean i lt
          · rw [r0.1, cb_even ev]
          · rw [r0.2, cb_odd (by omega)]
        · simpa only [Int.cast_ofNat_Int, Int.add_assoc, Int.reduceAdd] using r2
      refine ⟨2, fz, still 2 fz (by omega), ?_⟩
      rw [c2, c3] at r2
      have := two _ _ (y (q + 5)) (y (q + 6)) (y (q + 7)) (y (q + 8)) (y (q + 9)) (y (q + 10))
        (y (q + 11)) (y (q + 12)) r2
      simp only [credit, Int.cast_ofNat_Int, Int.add_assoc, Int.reduceAdd]
      rw [c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, ya, yb, yc]
      omega
  · have fz : FrontAt z (q + (0 : Nat)) := by
      rw [show q + ((0 : Nat) : Int) = q by omega]
      exact ⟨ev, clean, r0⟩
    refine ⟨0, fz, still 0 fz (by omega), ?_⟩
    rw [c0, c1] at r0
    have := rest _ _ _ (y (q + 3)) (y (q + 4)) (y (q + 5)) (y (q + 6)) (y (q + 7)) (y (q + 8))
      (y (q + 9)) (y (q + 10)) mis r0
    rw [show q + ((0 : Nat) : Int) = q by omega]
    simp only [credit]
    rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9]
    omega

/-- An unlocked front keeps to two cells a tick. After `t` ticks its place and its remaining
credit together exceed the start by at most `2 t`. -/
theorem front_run (x : Int → Bool) {p : Int} (f : FrontAt x p) (un : ¬ Lock x p) (t : Nat) :
    ∃ n : Nat, FrontAt (evol x t) (p + n) ∧ ¬ Lock (evol x t) (p + n) ∧
      n + credit (evol x t) (p + n) ≤ 2 * t + credit x p := by
  induction t with
  | zero => exact ⟨0, by simpa [evol] using f, by simpa [evol] using un, by simp [evol]⟩
  | succ t ih =>
    obtain ⟨n, fn, un, le⟩ := ih
    obtain ⟨j, fj, uj, lj⟩ := front_step (preAll_evol x t) fn un
    refine ⟨n + j, ?_, ?_, ?_⟩
    · simpa [Int.add_assoc] using fj
    · simpa [Int.add_assoc] using uj
    · simp only [Int.add_assoc] at lj
      rw [show p + ((n + j : Nat) : Int) = p + ((n : Int) + (j : Int)) by omega]
      omega

/-- The speed gap. From a front at `p` that is not locked, every tick `t` still shows a cell
that differs from the checkerboard among the first `2 t + 6` from `p`. Nothing is assumed to the
right. -/
theorem mismatch_within (x : Int → Bool) {p : Int} (f : FrontAt x p) (un : ¬ Lock x p) (t : Nat) :
    ∃ i, p ≤ i ∧ i < p + 2 * t + 6 ∧ evol x t i ≠ cb i := by
  obtain ⟨n, fn, -, le⟩ := front_run x f un t
  have := credit_le x p
  by_cases a : evol x t (p + n) = cb (p + n)
  · refine ⟨p + n + 1, by omega, by omega, ?_⟩
    intro b
    refine fn.2.2 ⟨by rw [a, cb_even fn.1], by rw [b, cb_odd (by have := fn.1; omega)]⟩
  · exact ⟨p + n, by omega, by omega, a⟩

/-- Fast means locked. If a front at `p` has cleared `2 t + 6` cells after `t` ticks, it was
locked at the start. With `t = 3` this is Quint's three-step theorem. -/
theorem lock_of_cleared (x : Int → Bool) {p : Int} (f : FrontAt x p) (t : Nat)
    (clear : ∀ i, p ≤ i → i < p + 2 * t + 6 → evol x t i = cb i) : Lock x p := by
  apply Classical.byContradiction
  intro un
  obtain ⟨i, l, r, n⟩ := mismatch_within x f un t
  exact n (clear i l r)

/-! ### The bound is attained -/

/-- The checkerboard on the left and the binary digits of `w` from 0 on. -/
def row (w : Nat) (i : Int) : Bool := if i < 0 then cb i else w.testBit i.toNat

private def tick (w : Nat) : Nat := (w <<< 1 ||| 1) ^^^ (w ||| w >>> 1)

private def run (w : Nat) : Nat → Nat
  | 0 => w
  | t + 1 => tick (run w t)

private theorem evol_row (w : Nat) : ∀ t, evol (row w) t = row (run w t)
  | 0 => rfl
  | t + 1 => by
    funext i
    rw [evol, evol_row w t]
    show _ = row (tick (run w t)) i
    generalize run w t = v
    by_cases neg : i < 0
    · by_cases e : i = -1
      · subst e
        simp [row, rule, cb]
      · simp only [row, neg, show i - 1 < 0 by omega, show i + 1 < 0 by omega, ite_true]
        exact cb_fixed i
    · obtain ⟨n, rfl⟩ : ∃ n : Nat, i = n := ⟨i.toNat, by omega⟩
      have nat : ∀ v m : Nat, row v m = v.testBit m := fun v m => by
        rw [row, ite_eq_right (by omega), Int.toNat_natCast]
      rw [nat (tick v)]
      cases n with
      | zero =>
        rw [show row v (((0 : Nat) : Int) - 1) = true by simp [row, cb],
          show ((0 : Nat) : Int) + 1 = ((1 : Nat) : Int) by omega, nat, nat]
        simp only [tick, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft,
          Nat.testBit_shiftRight, rule]
        rfl
      | succ n =>
        rw [show ((n + 1 : Nat) : Int) - 1 = (n : Int) by omega,
          show ((n + 1 : Nat) : Int) + 1 = ((n + 2 : Nat) : Int) by omega, nat, nat, nat]
        have : Nat.testBit 1 (n + 1) = false := by simp [Nat.testBit_add_one]
        simp [tick, this, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, rule, Nat.add_comm 1]

private def fastRow : Nat := 0x100007ee4215f8a69bc98c661277f0b71

/-- One row is at `2 t + 4` at every `t = 2, 6, 10, …, 42`, so neither the 2 nor the 4 in the speed
gap can be lowered on its own. -/
theorem attained : ∃ x : Int → Bool, FrontAt x 0 ∧ ¬ Lock x 0 ∧
    ∀ j < 11, FrontAt (evol x (4 * j + 2)) (2 * (4 * j + 2 : Nat) + 4) := by
  have left : ∀ v i, i < 0 → row v i = cb i := fun v i h => by simp [row, h]
  refine ⟨row fastRow, ⟨rfl, left _, by decide⟩, ?_, ?_⟩
  · rintro ⟨a, -, -, w⟩
    have := w 9 (by omega)
    revert this
    cases a <;> decide +kernel
  · intro j hj
    rw [evol_row]
    have key : ∀ j < 11, (∀ i < 2 * (4 * j + 2) + 4,
        (run fastRow (4 * j + 2)).testBit i = decide (i % 2 = 1)) ∧
        ¬ ((run fastRow (4 * j + 2)).testBit (2 * (4 * j + 2) + 4) = false ∧
          (run fastRow (4 * j + 2)).testBit (2 * (4 * j + 2) + 5) = true) := by decide +kernel
    obtain ⟨k, m⟩ := key j hj
    refine ⟨by omega, ?_, ?_⟩
    · intro i hi
      by_cases neg : i < 0
      · exact left _ i neg
      · obtain ⟨n, rfl⟩ : ∃ n : Nat, i = n := ⟨i.toNat, by omega⟩
        rw [cb_nat, ← k n (by omega), row, ite_eq_right neg, Int.toNat_natCast]
    · rw [show (2 * ((4 * j + 2 : Nat) : Int) + 4) = ((2 * (4 * j + 2) + 4 : Nat) : Int) by omega,
        show (((2 * (4 * j + 2) + 4 : Nat) : Int) + 1) = ((2 * (4 * j + 2) + 5 : Nat) : Int) by omega]
      simpa only [row, show ∀ n : Nat, ¬ ((n : Int) < 0) from fun n => by omega, ite_false,
        Int.toNat_natCast] using m

/-! ### The past of a finite change -/

/-- A row that is the checkerboard far to the left and differs at `i` has a front at or before
`i`. -/
theorem front_exists {z : Int → Bool} {a i : Int} (left : ∀ j, j < a → z j = cb j)
    (h : z i ≠ cb i) : ∃ p, p ≤ i ∧ FrontAt z p := by
  have key : ∀ n : Nat, ∀ a : Int, a % 2 = 0 → i < a + 2 * n → (∀ j, j < a → z j = cb j) →
      ∃ p, p ≤ i ∧ FrontAt z p := by
    intro n
    induction n with
    | zero => intro a _ b l; exact absurd (l i (by omega)) h
    | succ n ih =>
      intro a e b l
      by_cases c : z a = false ∧ z (a + 1) = true
      · refine ih (a + 2) (by omega) (by omega) ?_
        intro j hj
        obtain lt | rfl | rfl : j < a ∨ j = a ∨ j = a + 1 := by omega
        · exact l j lt
        · rw [c.1]; simp [cb, e]
        · rw [c.2]; simp [cb, show (a + 1) % 2 = 1 by omega]
      · refine ⟨a, ?_, e, l, c⟩
        apply Classical.byContradiction
        intro lt
        exact h (l i (by omega))
  exact key ((i - (a - a % 2)).toNat + 1) (a - a % 2) (by omega) (by omega)
    (fun j hj => left j (by omega))

/-- A front is unique. -/
theorem front_unique {z : Int → Bool} {p q : Int} (f : FrontAt z p) (g : FrontAt z q) : p = q := by
  have no : ∀ {p q : Int}, FrontAt z p → FrontAt z q → ¬ p < q := by
    intro p q f g lt
    have := f.1
    have := g.1
    refine f.2.2 ⟨?_, ?_⟩
    · rw [g.2.1 _ lt]; simp [cb, f.1]
    · rw [g.2.1 _ (by omega)]; simp [cb, show (p + 1) % 2 = 1 by omega]
  have := no f g
  have := no g f
  omega

theorem clean_before (x : Int → Bool) : ∀ (t : Nat) (p : Int),
    (∀ i, i < p → evol x t i = cb i) → ∀ i, i < p - 4 * t → x i = cb i
  | 0, p, h, i, hi => h i (by omega)
  | t + 1, p, h, i, hi => by
    refine clean_before x t (p - 4) ?_ i (by omega)
    exact fun j hj => pre_clean_left _ _ p ((preAll_evol x t).pre _) h j hj

/-- A finite change of the checkerboard enters the lock in its past exactly when the past once
runs more than `2 t + 4` ahead. -/
theorem locks_iff_outruns {y : Int → Bool} {p w : Int} (f : FrontAt y p)
    (right : ∀ i, w < i → y i = cb i) :
    (∃ (t : Nat) (z : Int → Bool) (L : Int), evol z t = y ∧ Lock z L) ↔
      ∃ (t : Nat) (z : Int → Bool) (i : Int), evol z t = y ∧ i < p - (2 * t + 4) ∧ z i ≠ cb i := by
  constructor
  · rintro ⟨t, z, L, e, l⟩
    let s := (L - p).toNat + t + 3
    refine ⟨s + t, iterPred y w (s + t), L - 4 * s, evol_iterPred y w right _, by omega, ?_⟩
    have back : evol (iterPred y w (s + t)) s = z := by
      apply evol_unique_of_cb_right t _ _ w
      · rw [← evol_add, evol_iterPred y w right, e]
      · intro i hi
        rw [← evol_add, evol_iterPred y w right]
        exact right i hi
    have l' : Lock (evol (iterPred y w (s + t)) s) L := by rw [back]; exact l
    rw [(front_exact _ s L l').2]
    cases cb (L - 4 * s) <;> decide
  · rintro ⟨t, z, i, e, far, n⟩
    obtain ⟨q, le, g⟩ := front_exists
      (clean_before z t p (fun i hi => by rw [e]; exact f.2.1 i hi)) n
    refine ⟨t, z, q, e, ?_⟩
    apply Classical.byContradiction
    intro un
    obtain ⟨m, h, -, b⟩ := front_run z g un t
    have := credit_le z q
    have := front_unique (e ▸ h) f
    omega

/-! ### Beside a black column -/

/-- The checkerboard up to `c` and `x` beyond. -/
def besides (x : Int → Bool) (c : Int) (i : Int) : Bool := if i ≤ c then cb i else x i

/-- Beside a black column. While an odd column `c` is black, the cells to its right move as if
the checkerboard were on its left: a front at `p` that does not begin with one of the two locked
words still shows a mismatch among the first `2 t + 6` cells from `p`. -/
theorem beside_black (x : Int → Bool) {c p : Int} (odd : c % 2 = 1) (t : Nat)
    (black : ∀ s < t, evol x s c = true) (lt : c < p) (f : FrontAt (besides x c) p)
    (un : ¬ Lock (besides x c) p) :
    ∃ i, p ≤ i ∧ i < p + 2 * t + 6 ∧ evol x t i ≠ cb i := by
  have same : ∀ s ≤ t, ∀ i, c < i → evol x s i = evol (besides x c) s i := by
    intro s
    induction s with
    | zero => intro _ i hi; simp [evol, besides, show ¬ i ≤ c by omega]
    | succ s ih =>
      intro le i hi
      have wall : evol x s c = evol (besides x c) s c := by
        obtain ⟨n, g, -⟩ := front_run _ f un s
        rw [black s (by omega), g.2.1 c (by omega)]
        simp [cb, odd]
      have all : ∀ j, c ≤ j → evol x s j = evol (besides x c) s j := by
        intro j hj
        by_cases e : j = c
        · rw [e, wall]
        · exact ih (by omega) j (by omega)
      rw [evol, evol, all _ (by omega), all _ (by omega), all _ (by omega)]
  obtain ⟨i, a, b, n⟩ := mismatch_within _ f un t
  exact ⟨i, a, b, by rwa [same t (Nat.le_refl t) i (by omega)]⟩

end Ruliology.CellularAutomata.Rule30CheckerboardFronts
