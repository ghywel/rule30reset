module

public import Ruliology.CellularAutomata.Rule30RightHalfReach
public import Ruliology.CellularAutomata.Rule30Settling
public import Ruliology.CellularAutomata.Rule30SuperluminalWaves
public import Ruliology.CellularAutomata.Rule30WestwardChains

/-!
# A word that the right half excludes stands at the edge of a repeating row

`Rule30RightHalfReach` splits the repeating columns `c` into two kinds. Either every right half makes what `c` sees of it repeat, and then `c`
is not a column of a row with a leftmost black cell. Or some row has the column `c` and no other repeating column. This module shows what
belongs to the first kind: a row `e` that repeats in space.

* `edge_of_ring`: in the first case a finite change of such a row `e` has the column `c` at site `0`, and every column to the west repeats.
* `alone_or_edge`: so every repeating column stands alone in some row, or at the edge of a finite change of a row that repeats in space.

Jen's theorem allows at most one repeating column after a finite change of white. So every exclusion of a word by the right half alone is an
exception to Jen's theorem for some row that repeats in space and takes the place of white. The rest is about columns `u` whose completed
black runs all have at least nine ticks, the class of `Rule30NineBlackWall` and `Rule30WestwardChains` (`LongRuns`).

* `column_iff`: **one left side for every right side.** A row has the column `u` at site `0` exactly if its cells `0, -1, -2, …` are the
  first cells of the chain of `u`. The cells to the right play no part.
* `clock`: for every `P ≥ 10` there are a row `e` that repeats in space and returns after `P` ticks, and a finite change of it in which the
  column `0` is white exactly at every `P`-th tick and every column to the west repeats. No return time of `e` is prime to `P`, so for a
  prime `P` the row `e` returns after exactly `P` ticks.
* `unbounded`: for every `B` there is such a row `e` with least spatial period above `B`.

**Proof.** What the column sees fixes the columns to the west, each from the two before it. If all have one period from one tick on, there are
finitely many neighbouring pairs, so the columns repeat in space. A trap (`traps_dense`) leaves the far cells on the right free, so they can be
those of `e`. If a return time of `e` were prime to `P`, `e` would not change at all, so it would be white or the checkerboard. White gives a
finite row with two repeating columns. A checkerboard moves in from the west and makes every column constant (`Rule30Settling`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30RingEdges
set_option autoImplicit false

open Rule30Jen Rule30Realization Rule30RightHalfReach Rule30Settling
open Rule30WestwardChains (LongRuns chain mask gate blocks blocks_longRuns blocks_periodic)
open Rule30InverseSpatialPeriod (Period)

/-- `y` is a finite change of `e`: finitely many cells differ, and at least one does. -/
def Edit (e y : Row) : Prop := y ≠ e ∧ ∃ a b : Int, ∀ i, i < a ∨ b < i → y i = e i

/-! ### The columns to the west close up -/

/-- Columns that are built westward and have one period from one tick on repeat in space from some place on, at every tick. -/
private theorem closes {f : Nat → Nat → Bool} {T P : Nat} (pos : 0 < P)
    (west : ∀ j t, f (j + 2) t = xor (f (j + 1) (t + 1)) (f (j + 1) t || f j t))
    (per : ∀ j t, T ≤ t → f j (t + P) = f j t) : ∃ a n, 0 < n ∧ ∀ j, a ≤ j → ∀ t, f (j + n) t = f j t := by
  have low : ∀ t, ∃ s, s < T + P ∧ ∀ j, f j t = f j s := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases h : t < T + P
      · exact ⟨t, h, fun _ => rfl⟩
      · obtain ⟨s, lt, e⟩ := ih (t - P) (by omega)
        refine ⟨s, lt, fun j => ?_⟩
        rw [← e j, ← per j (t - P) (by omega), show t - P + P = t by omega]
  let word (j : Nat) : List Bool := (List.range (2 * (T + P))).map fun r : Nat => f (j + r % 2) (r / 2)
  obtain ⟨a, b, lt, _, e⟩ := pigeonhole (2 * (T + P)) word (by intro; simp [word])
  have read (r : Nat) (hr : r < 2 * (T + P)) : f (a + r % 2) (r / 2) = f (b + r % 2) (r / 2) := by
    have := congrArg (fun l => l.getD r false) e
    simpa [word, List.getD_eq_getElem?_getD, hr] using this
  have go : ∀ k t, f (a + k) t = f (b + k) t ∧ f (a + k + 1) t = f (b + k + 1) t := by
    intro k
    induction k with
    | zero =>
      intro t
      obtain ⟨s, lt, e⟩ := low t
      have p := read (2 * s) (by omega)
      have q := read (2 * s + 1) (by omega)
      rw [show 2 * s % 2 = 0 by omega, show 2 * s / 2 = s by omega] at p
      rw [show (2 * s + 1) % 2 = 1 by omega, show (2 * s + 1) / 2 = s by omega] at q
      rw [e, e, e, e]
      exact ⟨p, q⟩
    | succ k ih =>
      intro t
      refine ⟨(ih t).2, ?_⟩
      rw [show a + (k + 1) + 1 = a + k + 2 by omega, show b + (k + 1) + 1 = b + k + 2 by omega, west, west, (ih (t + 1)).2, (ih t).2,
        (ih t).1]
  refine ⟨a, b - a, by omega, fun j hj t => ?_⟩
  have := (go (j - a) t).1
  rw [show a + (j - a) = j by omega, show b + (j - a) = j + (b - a) by omega] at this
  exact this.symm

section
variable {c : Nat → Bool} {R S : Int → Bool}

/-- The columns to the west of `c` depend on the right half only through what `c` sees of it. -/
private theorem lc_seen (h : ∀ t, seen c R t = seen c S t) (j t : Nat) : lc R c j t = lc S c j t := by
  have pair : ∀ j t, lc R c j t = lc S c j t ∧ lc R c (j + 1) t = lc S c (j + 1) t := by
    intro j
    induction j with
    | zero => exact fun t => ⟨rfl, congrArg (xor (c (t + 1))) (h t)⟩
    | succ j ih =>
      intro t
      refine ⟨(ih t).2, ?_⟩
      show xor (lc R c (j + 1) (t + 1)) (lc R c (j + 1) t || lc R c j t) = _
      rw [(ih (t + 1)).2, (ih t).2, (ih t).1]
      rfl
  exact (pair j t).1

private theorem lc_repeats {T P : Nat} (hc : ∀ t, T ≤ t → c (t + P) = c t) (hs : Beats (seen c) T P S) (j t : Nat) (ht : T ≤ t) :
    lc S c j (t + P) = lc S c j t := by
  have pair : ∀ j t, T ≤ t → lc S c j (t + P) = lc S c j t ∧ lc S c (j + 1) (t + P) = lc S c (j + 1) t := by
    intro j
    induction j with
    | zero =>
      intro t ht
      refine ⟨hc t ht, ?_⟩
      show xor (c (t + P + 1)) (seen c S (t + P)) = xor (c (t + 1)) (seen c S t)
      rw [show t + P + 1 = t + 1 + P by omega, hc _ (by omega), hs t ht]
    | succ j ih =>
      intro t ht
      refine ⟨(ih t ht).2, ?_⟩
      show xor (lc S c (j + 1) (t + P + 1)) (lc S c (j + 1) (t + P) || lc S c j (t + P)) = _
      rw [show t + P + 1 = t + 1 + P by omega, (ih (t + 1) (by omega)).2, (ih t ht).2, (ih t ht).1]
      rfl
  exact (pair j t ht).1

/-- **The ring and its edge.** Let `c` and what it sees of the right half `S` have the period `P` from tick `T` on, and let the cells
`1, …, m` of `S` decide what `c` sees. Then the cells far to the west are those of a row `e` that repeats in space and is on its loop from tick
`T` on, and a finite change `y` of `e` has the column `c`. -/
theorem edge {m T P : Nat} (pos : 0 < P) (hc : ∀ t, T ≤ t → c (t + P) = c t) (hs : Beats (seen c) T P S)
    (deaf : ∀ R, Agree m S R → ∀ t, seen c R t = seen c S t) :
    ∃ (e y : Row) (n a : Nat), 0 < n ∧ Period e n ∧ evol e (T + P) = evol e T ∧ (∀ j : Nat, a ≤ j → e (-(j : Int)) = lc S c j 0) ∧
      Edit e y ∧ (∀ t, evol y t 0 = c t) ∧ ∀ i, i ≤ 0 → ∀ t, T ≤ t → evol y (t + P) i = evol y t i := by
  have repeats := lc_repeats hc hs
  obtain ⟨a, n, hn, space⟩ := closes (f := lc S c) pos (fun _ _ => rfl) repeats
  have cells (R : Int → Bool) (i : Int) (hi : i ≤ 0) (t : Nat) : evol (conf R c) t i = lc R c (-i).toNat t := by
    rw [evol_conf, ite_eq_right (by omega)]
  have agree : Agrees (conf S c) (repeatWest (conf S c) (-a) n) (-a) := repeat_agrees hn fun i hi => by
    show evol (conf S c) 0 (i + n) = evol (conf S c) 0 i
    rw [cells S _ (by omega), cells S _ (by omega), show (-i).toNat = (-(i + n)).toNat + n by omega, space _ (by omega)]
  have pe := repeat_period (conf S c) (-a) n
  let e : Row := repeatWest (conf S c) (-a) n
  have far (j : Nat) (hj : a ≤ j) : e (-(j : Int)) = lc S c j 0 := by
    have := cells S (-(j : Int)) (by omega) 0
    rw [Int.neg_neg, Int.toNat_natCast] at this
    exact (agree _ (by omega)).symm.trans this
  let R : Int → Bool := fun p => if p ≤ m then S p else if p = m + 1 then !e (m + 1) else e p
  have same := lc_seen (deaf R fun p _ hp => ite_eq_left hp)
  refine ⟨e, conf R c, n, a, hn, pe, ?_, far, ⟨fun h => ?_, -a, m + 1, fun i hi => ?_⟩, (realize R c).2, fun i hi t ht => ?_⟩
  · have later (t : Nat) : Period (evol e t) n := fun i => by simpa using Rule30SuperluminalWaves.evol_periodic pe 1 t i
    refine periodic_unique (r := -a - (T + P : Nat)) hn hn (later _) (later _) fun i hi => ?_
    rw [← same_left agree (T + P) i hi, ← same_left agree T i (by omega), cells S i (by omega), cells S i (by omega), repeats _ T (by omega)]
  · have h := congrFun h (m + 1)
    rw [(realize R c).1 _ (by omega)] at h
    have : (!e (m + 1)) = e (m + 1) := by
      rw [← h]
      show _ = if (m : Int) + 1 ≤ m then _ else if (m : Int) + 1 = m + 1 then _ else _
      rw [ite_eq_right (by omega), ite_eq_left rfl, h]
    revert this; cases e (m + 1) <;> decide
  · rcases hi with hi | hi
    · have := (cells R i (by omega) 0).trans (same _ 0)
      rw [← far _ (by omega), show -(((-i).toNat : Nat) : Int) = i by omega] at this
      exact this
    · rw [(realize R c).1 _ (by omega)]
      show (if i ≤ m then _ else if i = m + 1 then _ else _) = _
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [cells R i hi, cells R i hi, same, same]
    exact repeats _ t ht

/-- **A word that the right half excludes stands at the edge of a repeating row.** -/
theorem edge_of_ring (hc : EventuallyPeriodic c) (h : RightHalfForces c) : ∃ (e y : Row) (n : Nat), 0 < n ∧ Period e n ∧ Edit e y ∧
    (∀ t, evol y t 0 = c t) ∧ ∀ i, i ≤ 0 → EventuallyPeriodic fun t => evol y t i := by
  obtain ⟨S, m, -, -, T, Q, hQ, trap⟩ := traps_dense (causal_seen c) h (fun _ => false) 0
  have deaf (R : Int → Bool) (hR : Agree (max m (T + Q)) S R) (t : Nat) : seen c R t = seen c S t := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases lt : t < T + Q
      · exact causal_seen c (T + Q) S R (fun p a b => hR p a (by omega)) t lt
      · have a := trap R (fun p a b => hR p a (by omega)) (t - Q) (by omega)
        have b := trap S (.refl m S) (t - Q) (by omega)
        rw [show t - Q + Q = t by omega] at a b
        rw [a, b, ih _ (by omega)]
  obtain ⟨U, P, hP, a, b⟩ := common_period hc ⟨T, Q, hQ, trap S (.refl m S)⟩
  obtain ⟨e, y, n, -, hn, pe, -, -, edit, col, west⟩ := edge hP a b deaf
  exact ⟨e, y, n, hn, pe, edit, col, fun i hi => ⟨U, P, hP, west i hi⟩⟩

/-- **Alone, or at the edge of a ring.** For every repeating column `c` some row has the column `c` at site `0` and no other repeating column, or
a finite change of a row that repeats in space has it there and every column to the west repeats. -/
theorem alone_or_edge (hc : EventuallyPeriodic c) :
    (∃ x : Row, (∀ t, evol x t 0 = c t) ∧ ∀ j, j ≠ 0 → ¬ EventuallyPeriodic fun t => evol x t j) ∨
    ∃ (e y : Row) (n : Nat), 0 < n ∧ Period e n ∧ Edit e y ∧ (∀ t, evol y t 0 = c t) ∧
      ∀ i, i ≤ 0 → EventuallyPeriodic fun t => evol y t i := by
  by_cases h : RightHalfForces c
  · exact .inr (edge_of_ring hc h)
  · exact .inl ((reach hc).1 h)

end

/-! ### Columns with long black runs -/

variable {u : Nat → Bool}

/-- What a column with long black runs sees does not depend on the right half. -/
theorem seen_long (hu : LongRuns u) (R : Int → Bool) (t : Nat) : seen u R t = mask u t := by
  have col := (realize R u).2
  have := gate hu.run (x := conf R u) (i := 0) (T := 0) (Or.inl hu.start) t fun r _ => by rw [Nat.zero_add]; exact col r
  rw [Nat.zero_add, col, evol_conf, ite_eq_left (by decide)] at this
  exact this

/-- So the columns to the west are the chain of the column, beside every right half. -/
theorem lc_long (hu : LongRuns u) (R : Int → Bool) (j t : Nat) : lc R u j t = chain u j t := by
  have pair : ∀ j t, lc R u j t = chain u j t ∧ lc R u (j + 1) t = chain u (j + 1) t := by
    intro j
    induction j with
    | zero => exact fun t => ⟨rfl, congrArg (xor (u (t + 1))) (seen_long hu R t)⟩
    | succ j ih =>
      intro t
      refine ⟨(ih t).2, ?_⟩
      show xor (lc R u (j + 1) (t + 1)) (lc R u (j + 1) t || lc R u j t) = _
      rw [(ih (t + 1)).2, (ih t).2, (ih t).1]
      rfl
  exact (pair j t).1

/-- **One left side for every right side.** -/
theorem column_iff (hu : LongRuns u) {x : Row} : (∀ t, evol x t 0 = u t) ↔ ∀ j : Nat, x (-(j : Int)) = chain u j 0 := by
  have cells (j : Nat) : conf x u (-(j : Int)) = chain u j 0 := by
    show (if 1 ≤ -(j : Int) then _ else _) = _
    rw [ite_eq_right (by omega), Int.neg_neg, Int.toNat_natCast, lc_long hu]
  constructor
  · intro h j
    rw [show x = conf x u from unique (fun p hp => ((realize x u).1 p hp).symm) fun t => (h t).trans ((realize x u).2 t).symm]
    exact cells j
  · intro h
    have : conf x u = x := funext fun p => by
      by_cases hp : 1 ≤ p
      · exact (realize x u).1 p hp
      · have a := cells (-p).toNat
        rw [← h, show -(((-p).toNat : Nat) : Int) = p by omega] at a
        exact a
    rw [← this]
    exact (realize x u).2

private theorem add_ticks (x : Row) (a b : Nat) : evol x (a + b) = evol (evol x a) b :=
  funext fun p => (Rule30ZeroBoundaryBarriers.evol_restart x a b p).symm

/-- Two return times of a row give their greatest common divisor. -/
private theorem return_gcd (e : Row) (m n : Nat) : evol e m = e → evol e n = e → evol e (Nat.gcd m n) = e := by
  induction m, n using Nat.gcd.induction with
  | H0 n => intro _ h; rwa [Nat.gcd_zero_left]
  | H1 m n _ ih =>
    intro hm hn
    have mul : ∀ k, evol e (m * k) = e := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [Nat.mul_succ, add_ticks, ih, hm]
    rw [Nat.gcd_rec]
    refine ih ?_ hm
    rwa [← Nat.div_add_mod n m, add_ticks, mul] at hn

/-- A row that does not change is white, or a checkerboard to the west. -/
private theorem fixed {e : Row} (h : evol e 1 = e) : (∀ i, e i = false) ∨ ∃ k, Striped e k := by
  have step (i : Int) : e (i - 1) = xor (e i) (e i || e (i + 1)) := by
    have := Rule30FiniteConfigs.evol_left e 0 i
    rwa [Nat.zero_add, h] at this
  by_cases w : ∀ i, e i = false
  · exact .inl w
  obtain ⟨i, hi⟩ := Classical.not_forall.mp w
  have hi : e i = true := by simpa using hi
  have two : ∀ m : Nat, e (i - 2 * m) = true ∧ e (i - 2 * m - 1) = false := by
    intro m
    induction m with
    | zero =>
      have := step i
      rw [hi] at this
      exact ⟨by simpa using hi, by simpa using this⟩
    | succ m ih =>
      have a := step (i - 2 * m - 1)
      rw [ih.2, show i - 2 * (m : Int) - 1 + 1 = i - 2 * m by omega, ih.1] at a
      have a : e (i - 2 * m - 1 - 1) = true := a
      have b := step (i - 2 * m - 1 - 1)
      rw [a] at b
      rw [show i - 2 * ((m + 1 : Nat) : Int) = i - 2 * m - 1 - 1 by omega]
      exact ⟨a, by simpa using b⟩
  refine .inr ⟨1 - i, i, fun j hj => ?_⟩
  have := two ((i - j) / 2).toNat
  unfold Rule30MultiStrainHealing.altZ
  rcases Int.emod_two_eq (i - j) with r | r
  · rw [show i - 2 * (((i - j) / 2).toNat : Int) = j by omega] at this
    rw [this.1, show (j + (1 - i)) % 2 = 1 by omega]; rfl
  · rw [show i - 2 * (((i - j) / 2).toNat : Int) - 1 = j by omega] at this
    rw [this.2, show (j + (1 - i)) % 2 = 0 by omega]; rfl

/-- If the column has a white tick, no return time of its ring is prime to its period. -/
private theorem return_shares (hu : LongRuns u) {P : Nat} (pos : 0 < P) (per : ∀ t, u (t + P) = u t) {w : Nat} (white : u w = false)
    {e : Row} {a : Nat} (far : ∀ j : Nat, a ≤ j → e (-(j : Int)) = chain u j 0) (ret : evol e P = e) {k : Nat} (hk : evol e k = e) :
    Nat.gcd k P ≠ 1 := by
  intro one
  have h := return_gcd e k P hk ret
  rw [one] at h
  let z : Row := conf (fun _ => false) u
  have right (p : Int) (hp : 1 ≤ p) : z p = false := (realize (fun _ => false) u).1 p hp
  have cells (j t : Nat) : evol z t (-(j : Int)) = chain u j t := by
    rw [evol_conf, ite_eq_right (by omega), Int.neg_neg, Int.toNat_natCast, lc_long hu]
  have west (i : Int) (hi : i ≤ -a) : z i = e i := by
    have b := far (-i).toNat (by omega)
    have c := cells (-i).toNat 0
    rw [show -(((-i).toNat : Nat) : Int) = i by omega] at b c
    exact c.trans b.symm
  have beat (j t : Nat) : evol z (t + P) (-(j : Int)) = evol z t (-(j : Int)) := by
    rw [cells, cells]; exact (Rule30WestwardChains.chain_periodic pos hu.start per j).1 t
  have many (t k : Nat) : u (t + k * P) = u t := Rule30WestwardChains.chain_periodic_mul pos hu.start per 0 t k
  rcases fixed h with no | ⟨k, s⟩
  · refine Rule30FiniteConfigs.jen_finite (x := z) ⟨a, fun p hp => ?_⟩ ⟨0, (cells 0 0).trans hu.start⟩ 0 (-1) (by decide)
      ⟨⟨0, P, pos, fun t _ => beat 0 t⟩, ⟨0, P, pos, fun t _ => beat 1 t⟩⟩
    rcases Int.lt_or_le 0 p with q | q
    · exact right p (by omega)
    · rw [west p (by omega), no]
  · obtain ⟨T, hT⟩ := striped_site (Agrees.striped (x := e) (y := z) (r := -a) (fun i hi => (west i hi).symm) s) 0
    have le : T ≤ T * P := Nat.le_mul_of_pos_right T pos
    have a := (cells 0 (0 + T * P)).symm.trans (hT _ (by omega))
    have b := (cells 0 (w + T * P)).symm.trans (hT _ (by omega))
    rw [show chain u 0 (0 + T * P) = u 0 from many 0 T, hu.start] at a
    rw [show chain u 0 (w + T * P) = u w from many w T, white] at b
    exact absurd (a.trans b.symm) (by decide)

/-- **A ring for every clock.** For every `P ≥ 10` there are a row `e` that repeats in space and returns after `P` ticks, and a finite change
`y` of it in which column `0` is white exactly at every `P`-th tick and every column to the west repeats after `P` ticks. Every return time
of `e` has a common factor with `P`. -/
theorem clock {P : Nat} (hP : 10 ≤ P) : ∃ (e y : Row) (n : Nat), 0 < n ∧ Period e n ∧ evol e P = e ∧
    (∀ k, evol e k = e → Nat.gcd k P ≠ 1) ∧ Edit e y ∧ (∀ t, evol y t 0 = decide (t % P ≠ P - 1)) ∧
    ∀ i, i ≤ 0 → ∀ t, evol y (t + P) i = evol y t i := by
  have hu : LongRuns (blocks (P - 1) 1) := blocks_longRuns (by omega)
  have per (t : Nat) : blocks (P - 1) 1 (t + P) = blocks (P - 1) 1 t := by
    have := blocks_periodic (P - 1) 1 t
    rwa [show P - 1 + 1 = P by omega] at this
  have read (t : Nat) : blocks (P - 1) 1 t = decide (t % P ≠ P - 1) := by
    unfold blocks
    rw [show P - 1 + 1 = P by omega]
    have := Nat.mod_lt t (show 0 < P by omega)
    exact decide_eq_decide.mpr (by omega)
  have pos : 0 < P := by omega
  obtain ⟨e, y, n, a, hn, pe, ret, far, edit, col, west⟩ := edge (S := fun _ => false) (m := 0) (T := 0) pos (fun t _ => per t)
    (fun t _ => by rw [seen_long hu, seen_long hu]; exact Rule30WestwardChains.mask_periodic pos hu.start per t)
    (fun R _ t => by rw [seen_long hu, seen_long hu])
  rw [Nat.zero_add] at ret
  refine ⟨e, y, n, hn, pe, ret, fun k hk => ?_, edit, fun t => (col t).trans (read t), fun i hi t => west i hi t (Nat.zero_le t)⟩
  refine return_shares hu pos per (w := P - 1) ?_ (fun j hj => (far j hj).trans (lc_long hu _ j 0)) ret hk
  rw [read, Nat.mod_eq_of_lt (by omega)]
  simp

/-- A row that repeats in space with `n` cells and returns at all does so within `2 ^ n` ticks. -/
private theorem return_soon {e : Row} {n P : Nat} (pe : Period e n) (hn : 0 < n) (pos : 0 < P) (ret : evol e P = e) :
    ∃ k, 0 < k ∧ k ≤ 2 ^ n ∧ evol e k = e := by
  obtain ⟨a, b, lt, le, eq⟩ := pigeonhole n (fun t => (List.range n).map fun r : Nat => evol e t r) (by intro; simp)
  have later (t : Nat) : Period (evol e t) n := fun i => by simpa using Rule30SuperluminalWaves.evol_periodic pe 1 t i
  have same : evol e b = evol e a := by
    funext i
    have lo := Int.emod_nonneg i (show (n : Int) ≠ 0 by omega)
    have hi := Int.emod_lt_of_pos i (show (0 : Int) < n by omega)
    have := congrArg (fun l => l.getD (i % n).toNat false) eq
    rw [Rule30PeriodicPreimageDepth.modulo_read (later b) i, Rule30PeriodicPreimageDepth.modulo_read (later a) i, ← Int.toNat_of_nonneg lo]
    simpa [List.getD_eq_getElem?_getD, show (i % n).toNat < n by omega] using this.symm
  have mul : ∀ k, evol e (P * k) = e := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ, add_ticks, ih, ret]
  have big : a ≤ P * a := Nat.le_mul_of_pos_left a pos
  refine ⟨b - a, by omega, by omega, ?_⟩
  have u := add_ticks e b (P * a - a)
  rw [same, ← add_ticks, show a + (P * a - a) = P * a by omega, mul, show b + (P * a - a) = P * a + (b - a) by omega, add_ticks, mul] at u
  exact u

private def product : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * product k

private theorem dvd_product {k : Nat} (pos : 0 < k) : ∀ {m : Nat}, k ≤ m → k ∣ product m
  | 0, h => absurd h (by omega)
  | m + 1, h => by
    rcases Nat.lt_or_eq_of_le h with h | h
    · exact Nat.dvd_trans (dvd_product pos (by omega)) (Nat.dvd_mul_left _ _)
    · subst h; exact Nat.dvd_mul_right _ _

private theorem product_pos : ∀ m, 0 < product m
  | 0 => by decide
  | m + 1 => Nat.mul_pos (by omega) (product_pos m)

/-- **Exceptions of every size.** For every `B` there are a row `e` with least spatial period above `B` and a finite change of it after which
every column up to site `0` repeats, all with one period and from the first tick. -/
theorem unbounded (B : Nat) : ∃ (e y : Row) (n P : Nat), B < n ∧ Period e n ∧ (∀ m, 0 < m → m < n → ¬ Period e m) ∧ Edit e y ∧
    0 < P ∧ ∀ i, i ≤ 0 → ∀ t, evol y (t + P) i = evol y t i := by
  have big := product_pos (2 ^ B)
  obtain ⟨e, y, n₀, h0, pe, ret, share, edit, -, west⟩ := clock (P := 10 * product (2 ^ B) + 1) (by omega)
  obtain ⟨n, ⟨hn, pn⟩, least⟩ := Rule30DrivenLeft.exists_least_nat (P := fun n => 0 < n ∧ Period e n) ⟨n₀, h0, pe⟩
  refine ⟨e, y, n, _, Classical.byContradiction fun le => ?_, pn, fun m a b c => least m b ⟨a, c⟩, edit, by omega, west⟩
  obtain ⟨k, hk, top, back⟩ := return_soon pn hn (by omega) ret
  have div : k ∣ product (2 ^ B) := dvd_product hk (Nat.le_trans top (Nat.pow_le_pow_right (by decide) (by omega)))
  refine share k back (Nat.dvd_one.mp ?_)
  have a := Nat.gcd_dvd_left k (10 * product (2 ^ B) + 1)
  have b := Nat.gcd_dvd_right k (10 * product (2 ^ B) + 1)
  exact (Nat.dvd_add_right (Nat.dvd_trans a (Nat.dvd_trans div (Nat.dvd_mul_left _ _)))).mp b

end Ruliology.CellularAutomata.Rule30RingEdges
