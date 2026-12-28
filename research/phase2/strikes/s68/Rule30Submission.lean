import Rule30PrizeKit
import Ruliology.CellularAutomata.Rule30AgedLeftDiagonals
import Ruliology.CellularAutomata.Rule30LeftUnbounded
import Ruliology.CellularAutomata.Rule30LightCone

set_option autoImplicit false

namespace Rule30Submission
open Ruliology.CellularAutomata

/-! ### Carried from the kit, newer than the verifier's commit: white diagonals followed by black ones, beyond any depth, from Rule30RootedWhiteReturns -/

namespace Rule30RootedWhiteReturns
open Rule30AgedLeftDiagonals
open Rule30LeftUnbounded (code code_lt code_inj pigeonhole)

abbrev Column := Nat → Bool

abbrev ProfilePair := Column × Column

private def z : Column := fun _ => false

private def sig (d : Nat → Column) : Nat → ProfilePair
  | 0 => (z,z)
  | 1 => (z,d 0)
  | n+2 => (d n,d (n+1))

private def back (v : ProfilePair) : ProfilePair :=
  (fun t => xor (v.2 (t+1)) (v.1 t || v.2 t), v.1)

private theorem back_zero : back (z,z) = (z,z) := rfl

private theorem back_sig {d : Nat → Column} (hd : Recurrence d) (i : Nat) :
    back (sig d (i+1)) = sig d i := by
  apply Prod.ext
  · funext t
    match i with
    | 0 => change xor (d 0 (t+1)) (false || d 0 t) = false
           rw [hd.1]; cases d 0 t <;> rfl
    | 1 => change xor (d 1 (t+1)) (d 0 t || d 1 t) = false
           rw [hd.2.1]; cases d 0 t <;> cases d 1 t <;> rfl
    | n+2 =>
      change xor (d (n+2) (t+1)) (d (n+1) t || d (n+2) t) = d n t
      rw [hd.2.2]; cases d n t <;> cases d (n+1) t <;> cases d (n+2) t <;> rfl
  · cases i with
    | zero => rfl
    | succ i => cases i <;> rfl

private theorem sig_pos {d : Nat → Column} (hd : Recurrence d) (h0 : d 0 0 = true) :
    ∀ n, sig d (n+1) ≠ (z,z) := by
  intro n
  induction n with
  | zero =>
    intro e
    have h := congrArg (fun v : ProfilePair => v.2 0) e
    change d 0 0 = false at h
    rw [h0] at h; contradiction
  | succ n ih =>
    intro h
    apply ih
    rw [← back_sig hd (n+1),h,back_zero]

private theorem distinct {d : Nat → Column} (hd : Recurrence d) (h0 : d 0 0 = true) :
    ∀ i j, i<j → sig d i ≠ sig d j := by
  intro i
  induction i with
  | zero =>
    intro j hj h
    cases j with
    | zero => omega
    | succ j => exact sig_pos hd h0 j h.symm
  | succ i ih =>
    intro j hj h
    cases j with
    | zero => omega
    | succ j => exact ih j (by omega) (by rw [← back_sig hd i, ← back_sig hd j,h])

private theorem period_code {a b : Column} {p : Nat} (hp : 0<p)
    (ha : PeriodFrom a 0 p) (hb : PeriodFrom b 0 p) (hc : code a p = code b p) : a=b := by
  funext t
  have decomp : t%p + (t/p)*p = t := by simpa [Nat.mul_comm] using Nat.mod_add_div t p
  calc a t = a (t%p) := by
         simpa [decomp] using period_mul ha (t/p) (t%p) (Nat.zero_le _)
       _ = b (t%p) := code_inj _ _ _ hc _ (Nat.mod_lt _ hp)
       _ = b t := by simpa [decomp] using (period_mul hb (t/p) (t%p) (Nat.zero_le _)).symm

private theorem two_code {d : Nat → Column} (hd : Recurrence d) (h0 : d 0 0=true)
    {p : Nat} (hp : 0<p) (m : Nat) (periods : ∀ i, i≤m+1 → PeriodFrom (d i) 0 p) :
    m+1 ≤ 2^p * 2^p := by
  let num := fun i => code (d (i+1)) p + 2^p * code (d i) p
  have base : 0 < 2^p := Nat.two_pow_pos _
  apply pigeonhole (2^p*2^p) (m+1) num
  · intro i _
    have h := code_lt (d i) p
    have h' := code_lt (d (i+1)) p
    have h'' := Nat.mul_le_mul_right (2^p) (show code (d i) p + 1 ≤ 2^p by omega)
    dsimp [num]; rw [Nat.mul_comm (2^p) (code (d i) p)]; rw [Nat.add_mul,Nat.one_mul] at h''; omega
  · intro i j hi hj h
    have high := congrArg (fun v => v / 2^p) h
    have low := congrArg (fun v => v % 2^p) h
    simp [num, Nat.add_mul_div_left _ _ base, Nat.div_eq_of_lt (code_lt _ _),
          Nat.mod_eq_of_lt (code_lt _ _)] at high low
    have e : sig d (i+2) = sig d (j+2) :=
      Prod.ext (period_code hp (periods _ (by omega)) (periods _ (by omega)) high)
               (period_code hp (periods _ (by omega)) (periods _ (by omega)) low)
    by_cases lt : i<j
    · exact False.elim (distinct hd h0 _ _ (by omega) e)
    by_cases gt : j<i
    · exact False.elim (distinct hd h0 _ _ (by omega) e.symm)
    omega

/-- Every black-edged strip eventually leaves any prescribed common clock. -/
theorem escapes_clock {d : Nat → Column} (hd : Recurrence d) (h0 : d 0 0=true)
    {p : Nat} (hp : 0<p) : ∃ j, j ≤ 2^p*2^p+1 ∧ ¬PeriodFrom (d j) 0 p := by
  classical
  apply Classical.byContradiction
  intro h
  have hall : ∀ i, i ≤ 2^p*2^p+1 → PeriodFrom (d i) 0 p := by
    intro i hi
    apply Classical.byContradiction
    intro bad
    exact h ⟨i,hi,bad⟩
  have hbad := two_code hd h0 hp _ hall
  omega

private theorem first_at (pred : Nat → Prop) (n : Nat) (hn : pred n) :
    ∃ m, m ≤ n ∧ pred m ∧ ∀ i, i<m → ¬pred i := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ i, i<n ∧ pred i
    · obtain ⟨i, hin, hi⟩ := e
      obtain ⟨m, hm, hp, hfirst⟩ := ih i hin hi
      exact ⟨m, by omega, hp, hfirst⟩
    · exact ⟨n, by omega, hn, fun i hi h => e ⟨i,hi,h⟩⟩

private theorem white_flip {a x : Column} {p : Nat} (ha : PeriodFrom a 0 p)
    (step : ∀ t, x (t+1) = xor (a t) (x t)) (loss : ¬PeriodFrom x 0 p) :
    ∀ t, x (t+p) = !(x t) := by
  have same : x p ≠ x 0 := by
    intro e
    apply loss
    intro t _
    induction t with
    | zero => simpa using e
    | succ t ih =>
      rw [show t+1+p=(t+p)+1 by omega, step (t+p), step t,ha t (by omega),ih (by omega)]
  intro t
  induction t with
  | zero => cases hp : x p <;> cases h : x 0 <;> simp_all
  | succ t ih =>
    rw [show t+1+p=(t+p)+1 by omega,step (t+p),step t,ha t (by omega),ih]
    cases a t <;> cases x t <;> rfl

/-- Beyond any already settled pointed prefix, the first loss of its common
clock occurs immediately after a permanently white wheel. The next column
is antiperiodic at that clock, at every tick including the marked phase. -/
theorem first_clock_loss {d : Nat → Column} (hd : Recurrence d) (h0 : d 0 0=true)
    (recurrent : ∀ j, ∃ q, 0<q ∧ PeriodFrom (d j) 0 q)
    {p m : Nat} (hp : 0<p) (hm : 1≤m)
    (hprefix : ∀ i, i≤m → PeriodFrom (d i) 0 p) :
    ∃ j, m≤j ∧ j+1 ≤ 2^p*2^p+1 ∧
      (∀ i, i≤j → PeriodFrom (d i) 0 p) ∧
      (∀ t, d j t=false) ∧ (∀ t, d (j+1) (t+p) = !(d (j+1) t)) := by
  classical
  obtain ⟨n, hn, bad⟩ := escapes_clock hd h0 hp
  obtain ⟨k, hkn, hk, first⟩ := first_at (fun i => ¬PeriodFrom (d i) 0 p) n bad
  have good : ∀ i, i<k → PeriodFrom (d i) 0 p := fun i hi => Classical.not_not.mp (first i hi)
  have hmk : m<k := by
    by_cases h : k≤m
    · exact False.elim (hk (hprefix k h))
    · omega
  obtain ⟨i, rfl⟩ : ∃ i, k=i+2 := ⟨k-2, by omega⟩
  have white : ∀ t, d (i+1) t=false := by
    intro t
    cases h : d (i+1) t with
    | false => rfl
    | true =>
      obtain ⟨q,hq,hperiod⟩ := recurrent (i+2)
      exact False.elim (hk (reset_inherits (hd.2.2 i) (good i (by omega))
        (good (i+1) (by omega)) hperiod hq (Nat.zero_le t) h))
  refine ⟨i+1,by omega,by omega,fun j hj => good j (by omega),white,?_⟩
  apply white_flip (good i (by omega)) _ hk
  intro t
  simpa only [white,Bool.false_or] using hd.2.2 i t

/-- A white wheel and a black wheel two places deeper occur beyond any cutoff.
The common-prefix clock hypothesis is satisfied by the pointed cycle systems. -/
theorem unbounded_anchors {d : Nat → Column} (hd : Recurrence d) (h0 : d 0 0=true)
    (clocks : ∀ m, ∃ p, 0<p ∧ ∀ i, i≤m → PeriodFrom (d i) 0 p) (lo : Nat) :
    ∃ j, lo≤j ∧ (∀ t, d j t=false) ∧ (∀ t, d (j+2) t=true) := by
  have recurrent : ∀ j, ∃ p, 0<p ∧ PeriodFrom (d j) 0 p := by
    intro j
    obtain ⟨p,hp,h⟩ := clocks j
    exact ⟨p,hp,h j (by omega)⟩
  obtain ⟨p,hp,hprefix⟩ := clocks (lo+1)
  obtain ⟨j,hj,_,_,hw,anti⟩ := first_clock_loss hd h0 recurrent hp (by omega : 1≤lo+1) hprefix
  have blackTick : ∃ t, d (j+1) t=true := by
    cases h : d (j+1) 0 with
    | true => exact ⟨0,h⟩
    | false => exact ⟨0+p,by rw [anti 0,h]; rfl⟩
  obtain ⟨t,ht⟩ := blackTick
  have latch : ∀ k, d (j+2) (t+1+k)=true := by
    intro k
    induction k with
    | zero => simp [hd.2.2,hw,ht]
    | succ k ih =>
      rw [show t+1+(k+1)=(t+1+k)+1 by omega,hd.2.2,hw,ih]; simp
  obtain ⟨q,hq,hper⟩ := recurrent (j+2)
  refine ⟨j,by omega,hw,?_⟩
  intro u
  have le : t+1 ≤ (t+1)*q := by
    simpa using Nat.mul_le_mul_left (t+1) (show 1≤q by omega)
  have e := latch (u+(t+1)*q-(t+1))
  rw [show t+1+(u+(t+1)*q-(t+1))=u+(t+1)*q by omega, period_mul hper _ u (by omega)] at e
  exact e

end Rule30RootedWhiteReturns

/-! ### Carried from the kit, newer than the verifier's commit: a common clock of a prefix, from Rule30RecurrentStrip -/

namespace Rule30RecurrentStrip
open Rule30AgedLeftDiagonals Rule30RootedWhiteReturns

def Clock (d : Nat → Column) (m p : Nat) := ∀ i, i ≤ m → PeriodFrom (d i) 0 p

end Rule30RecurrentStrip

/-! ### Carried from the kit, newer than the verifier's commit: a clock for every prefix, from Rule30RelaxedWindows -/

namespace Rule30RelaxedWindows
open Rule30RecurrentStrip Rule30RootedWhiteReturns

abbrev PrefixClocks (d : Nat → Column) := ∀ m, ∃ p, 0 < p ∧ Clock d m p

end Rule30RelaxedWindows

/-! ### Carried from the kit, newer than the verifier's commit: the recurrent copy of a settled left side, from Rule30ClockReach -/

namespace Rule30ClockReach
open Rule30AgedLeftDiagonals Rule30RelaxedWindows

private theorem liftClock {f : Nat → Bool} {T n m : Nat} (h : PeriodFrom f T (2^n))
    (le : n ≤ m) : PeriodFrom f T (2^m) := by
  intro t ht
  have c := period_mul h (2^(m-n)) t ht
  rwa [←Nat.pow_add,show m-n+n=m by omega] at c

/-- The recurrent copy. Delaying diagonal i by 2^i gives a solution of the same recurrence that is
periodic from tick 0 and agrees with diagonal i from tick 2^i on. -/
theorem recurrent_copy {b : Nat → Nat → Bool} (law : Recurrence b) (root : b 0 0 = true) :
    ∃ d, Recurrence d ∧ d 0 0 = true ∧ PrefixClocks d ∧
      ∀ i, PeriodFrom (d i) 0 (2^i) ∧ ∀ t, 2^i ≤ t → d i t = b i t := by
  let d := fun i t => b i (t+2^i)
  have shifted (i t m : Nat) (fit : i ≤ m) : d i t = b i (t+2^m) := by
    have pos := Nat.two_pow_pos i
    have c := liftClock (uniform_period law i) fit (t+2^i) (by omega)
    have h := uniform_period law i (t+2^m)
      (by have := Nat.pow_le_pow_right (by decide : 0<2) fit; omega)
    rw [show t+2^m+2^i=t+2^i+2^m by omega,c] at h
    exact h
  have cycle (i : Nat) : PeriodFrom (d i) 0 (2^i) :=
    fun t _ => uniform_period law i (t+2^i) (by have := Nat.two_pow_pos i; omega)
  refine ⟨d, ⟨?_,?_,?_⟩,?_,?_,
    fun i => ⟨cycle i,fun t ht => uniform_period law i t (by omega)⟩⟩
  · intro t
    simp only [d,law.1]
  · intro t
    rw [shifted 1 _ 1 (by omega),shifted 0 _ 1 (by omega),shifted 1 t 1 (by omega),
      show t+1+2^1=t+2^1+1 by omega,law.2.1]
  · intro i t
    rw [shifted (i+2) (t+1) (i+2) (by omega),shifted i t (i+2) (by omega),
        shifted (i+1) t (i+2) (by omega),shifted (i+2) t (i+2) (by omega),
        show t+1+2^(i+2)=t+2^(i+2)+1 by omega,law.2.2]
  · exact (law.1 0).trans root
  · exact fun m => ⟨2^m,Nat.two_pow_pos _,fun i hi => liftClock (cycle i) hi⟩

end Rule30ClockReach

/-!
# Rule 30: the connected clusters of black cells

Join two black cells of the space-time picture when they share a side (left, right, up or down,
never a corner). The new cell is `left xor (centre or right)`, so below a black cell the colour is
the opposite of its left neighbour. Exactly one of those two cells is black, and `next` moves to it:
left if black, otherwise down. Every join of two black cells is such a step, taken from one side or
the other (`join_iff_next`). The clusters are therefore the trees of a coalescing walk, the strike:
two black cells are connected exactly when their strikes meet (`linked_iff_meet`).

* `one_outlet`: cut the picture below row `T`. Each cluster of the part above has exactly one black
  run in row `T`.
* `cluster_convex`: clusters are convex among the black cells ordered by row and column. In each
  column, and in each row, the black cells of one cluster are consecutive black cells.
* `reaches_column`: in a row with a white left half every strike crosses every column to its west.
* `turns_agree_iff`, `turns_realize`: the first `n` turns of a strike and the `n` cells to the left
  of its start determine each other, for every right half. Every infinite sequence of turns has
  exactly one left half.
* `wheel_separates`: a left diagonal that has turned white for good is a wall between clusters.
* `infinitely_many_clusters`: a row with a leftmost black cell has infinitely many clusters whose
  strikes are held between two such walls. These strikes travel west at exactly one cell a row up to
  a bounded error.
* `bounded_strike_periodic`, `bounded_strike_leaves_columns`: a strike that keeps within a bounded
  distance of a left diagonal in the end repeats exactly, moved `q` rows down and `q` cells west.
  Its cluster has finitely many cells in any column.
-/
namespace Rule30Strikes
open Rule30Realization (evol)
open Rule30Jen (rule)
open Rule30FiniteDiagonals (Ld)

/-- A cell of the space-time picture: the row, then the column. -/
abbrev Cell := Nat × Int

/-- The cell is black in the evolution of the row `x`. -/
def Black (x : Int → Bool) (p : Cell) : Prop := evol x p.1 p.2 = true

/-- The two cells share a side. -/
def Touch (p q : Cell) : Prop :=
  p.1 = q.1 ∧ (q.2 = p.2 + 1 ∨ p.2 = q.2 + 1) ∨ p.2 = q.2 ∧ (q.1 = p.1 + 1 ∨ p.1 = q.1 + 1)

/-- `q` can be reached from `p` through cells of `S`, each sharing a side with the one before. -/
inductive Linked (S : Cell → Prop) (p : Cell) : Cell → Prop
  | refl : S p → Linked S p p
  | step {q r : Cell} : Linked S p q → Touch q r → S r → Linked S p r

/-- The onward cell: the left neighbour if it is black, otherwise the cell below. -/
def next (x : Int → Bool) (p : Cell) : Cell :=
  if evol x p.1 (p.2 - 1) then (p.1, p.2 - 1) else (p.1 + 1, p.2)

private def iter (f : Cell → Cell) (p : Cell) : Nat → Cell
  | 0 => p
  | n + 1 => f (iter f p n)

/-- The strike from `p`: the cell after `n` onward steps. -/
def strike (x : Int → Bool) (p : Cell) : Nat → Cell
  | 0 => p
  | n + 1 => next x (strike x p n)

variable {x : Int → Bool}

/-! ### One way out -/

private theorem below {t : Nat} {z : Int} (h : evol x t z = true) :
    evol x (t + 1) z = !evol x t (z - 1) := by
  show rule _ _ _ = _
  rw [h]; cases evol x t (z - 1) <;> rfl

private theorem next_black {p : Cell} (h : Black x p) : Black x (next x p) := by
  unfold next Black; split
  · assumption
  · next w => show evol x (p.1 + 1) p.2 = true
              rw [below h]; simpa using w

private theorem next_touch (p : Cell) : Touch p (next x p) := by
  unfold next Touch; split <;> simp <;> omega

/-- The joins of black cells are the onward steps and nothing else. As every black cell has one
onward cell, and an onward step raises row minus column by one, the black cells form a forest. -/
theorem join_iff_next {p q : Cell} (hp : Black x p) (hq : Black x q) :
    Touch p q ↔ next x p = q ∨ next x q = p := by
  constructor
  · rintro (⟨a, b | b⟩ | ⟨a, b | b⟩)
    · right; unfold Black at hp; unfold next
      rw [← a, show q.2 - 1 = p.2 by omega, ite_eq_left hp]
    · left; unfold Black at hq; unfold next
      rw [a, show p.2 - 1 = q.2 by omega, ite_eq_left hq]
    · left; unfold Black at hq; rw [b, ← a, below hp] at hq
      unfold next; rw [ite_eq_right (by simpa using hq), a, ← b]
    · right; unfold Black at hp; rw [b, a, below hq] at hp
      unfold next; rw [ite_eq_right (by simpa using hp), ← a, ← b]
  · rintro (h | h)
    · rw [← h]; exact next_touch p
    · have := next_touch (x := x) q
      rw [h] at this; unfold Touch at this ⊢; omega

private theorem Linked.head {S : Cell → Prop} {p q : Cell} (h : Linked S p q) : S p := by
  induction h with
  | refl h => exact h
  | step _ _ _ ih => exact ih

private theorem Linked.last {S : Cell → Prop} {p q : Cell} (h : Linked S p q) : S q := by
  cases h with
  | refl h => exact h
  | step _ _ h => exact h

private theorem touch_symm {p q : Cell} (h : Touch p q) : Touch q p := by unfold Touch at *; omega

/-- Two links that share a cell make one. -/
theorem Linked.trans {S : Cell → Prop} {p q r : Cell} (h : Linked S p q) (k : Linked S q r) :
    Linked S p r := by
  induction k with
  | refl => exact h
  | step _ t s ih => exact ih.step t s

/-- Links run both ways. -/
theorem Linked.symm {S : Cell → Prop} {p q : Cell} (h : Linked S p q) : Linked S q p := by
  induction h with
  | refl h => exact .refl h
  | step l t s ih => exact ((Linked.refl s).step (touch_symm t) l.last).trans ih

private theorem iter_add (f : Cell → Cell) (p : Cell) (m : Nat) :
    ∀ n, iter f p (m + n) = iter f (iter f p m) n
  | 0 => rfl
  | n + 1 => congrArg f (iter_add f p m n)

private theorem strike_iter (p : Cell) : ∀ n, strike x p n = iter (next x) p n
  | 0 => rfl
  | n + 1 => congrArg (next x) (strike_iter p n)

private theorem strike_add (p : Cell) (m n : Nat) : strike x p (m + n) = strike x (strike x p m) n := by
  simp only [strike_iter, iter_add]

private theorem strike_black {p : Cell} (h : Black x p) : ∀ n, Black x (strike x p n)
  | 0 => h
  | n + 1 => next_black (strike_black h n)

/-- If every join in `S` is a step of `f` one way or the other, linked cells run into each other
under `f`. -/
private theorem meet_of_linked {S : Cell → Prop} {f : Cell → Cell}
    (join : ∀ q r, S q → S r → Touch q r → f q = r ∨ f r = q) {p q : Cell} (h : Linked S p q) :
    ∃ m n, iter f p m = iter f q n := by
  induction h with
  | refl => exact ⟨0, 0, rfl⟩
  | @step q r l t s ih =>
    obtain ⟨m, n, e⟩ := ih
    rcases join q r l.last s t with g | g
    · cases n with
      | zero => exact ⟨m + 1, 0, (congrArg f e).trans g⟩
      | succ n =>
        refine ⟨m, n, ?_⟩
        rw [e, Nat.add_comm, iter_add]; exact congrArg (iter f · n) g
    · refine ⟨m, n + 1, ?_⟩
      rw [e, Nat.add_comm n 1, iter_add]; exact congrArg (iter f · n) g.symm

private theorem linked_iter {S : Cell → Prop} {f : Cell → Cell}
    (go : ∀ q, S q → S (f q) ∧ (f q = q ∨ Touch q (f q))) {p : Cell} (h : S p) :
    ∀ n, Linked S p (iter f p n)
  | 0 => .refl h
  | n + 1 => by
    have l := linked_iter go h n
    obtain ⟨s, e | t⟩ := go _ l.last
    · show Linked S p (f _); rw [e]; exact l
    · exact l.step t s

/-- A strike stays in the cluster of its first cell. -/
theorem linked_strike {p : Cell} (h : Black x p) (n : Nat) : Linked (Black x) p (strike x p n) := by
  rw [strike_iter]; exact linked_iter (fun q hq => ⟨next_black hq, .inr (next_touch q)⟩) h n

/-- Two black cells lie in one cluster exactly when their strikes meet. -/
theorem linked_iff_meet {p q : Cell} (hp : Black x p) (hq : Black x q) :
    Linked (Black x) p q ↔ ∃ m n, strike x p m = strike x q n := by
  constructor
  · intro h
    simpa only [strike_iter] using meet_of_linked (fun _ _ a b => (join_iff_next a b).1) h
  · rintro ⟨m, n, e⟩
    have := linked_strike hp m
    rw [e] at this; exact this.trans (linked_strike hq n).symm

/-! ### One outlet for each black run of a row -/

/-- The onward step held at the left end of a black run once row `T` is reached. -/
private def stop (x : Int → Bool) (T : Nat) (p : Cell) : Cell :=
  if evol x p.1 (p.2 - 1) then (p.1, p.2 - 1) else if p.1 < T then (p.1 + 1, p.2) else p

private theorem stop_go {T : Nat} (q : Cell) (h : Black x q ∧ q.1 ≤ T) :
    (Black x (stop x T q) ∧ (stop x T q).1 ≤ T) ∧ (stop x T q = q ∨ Touch q (stop x T q)) := by
  have b := next_black h.1
  have t := next_touch (x := x) q
  unfold next at b t; unfold stop
  split
  · rename_i w; rw [ite_eq_left w] at b t; exact ⟨⟨b, h.2⟩, .inr t⟩
  · rename_i w; rw [ite_eq_right w] at b t
    split
    · exact ⟨⟨b, by simp only; omega⟩, .inr t⟩
    · exact ⟨h, .inl rfl⟩

private theorem stop_join {T : Nat} (q r : Cell) (hq : Black x q ∧ q.1 ≤ T) (hr : Black x r ∧ r.1 ≤ T)
    (t : Touch q r) : stop x T q = r ∨ stop x T r = q := by
  have one : ∀ a b : Cell, b.1 ≤ T → next x a = b → stop x T a = b := by
    intro a b hb e
    unfold next at e; unfold stop
    split
    · rename_i w; rwa [ite_eq_left w] at e
    · rename_i w; rw [ite_eq_right w] at e
      rw [ite_eq_left (by rw [← e] at hb; simp only at hb; omega)]; exact e
  rcases (join_iff_next hq.1 hr.1).1 t with h | h
  · exact .inl (one q r hr.2 h)
  · exact .inr (one r q hq.2 h)

/-- Cut the picture below row `T`, where every row down to `T` has white cells arbitrarily far to
the west, as from any row with a white left half. Each cluster of the part above contains the left
end of exactly one black run of row `T`. So that part has as many clusters as row `T` has black
runs, and two runs are never joined through the rows above. -/
theorem one_outlet {T : Nat} (white : ∀ t, t ≤ T → ∀ z, ∃ y, y ≤ z ∧ evol x t y = false) {p : Cell}
    (hp : Black x p) (hT : p.1 ≤ T) :
    ∃ y, (evol x T y = true ∧ evol x T (y - 1) = false) ∧
      Linked (fun q => Black x q ∧ q.1 ≤ T) p (T, y) ∧
      ∀ z, evol x T z = true ∧ evol x T (z - 1) = false →
        Linked (fun q => Black x q ∧ q.1 ≤ T) p (T, z) → z = y := by
  have fixed : ∀ y, evol x T (y - 1) = false → ∀ n, iter (stop x T) (T, y) n = (T, y) := by
    intro y hy n
    induction n with
    | zero => rfl
    | succ n ih =>
      show stop x T _ = _
      rw [ih]; simp [stop, hy]
  -- from a black cell the held walk reaches the left end of its run
  have left : ∀ (k : Nat) (t : Nat) (z : Int), t ≤ T → evol x t (z - k) = false → evol x t z = true →
      ∃ n y, iter (stop x T) (t, z) n = (t, y) ∧ evol x t y = true ∧ evol x t (y - 1) = false := by
    intro k
    induction k with
    | zero => intro t z _ a b; simp [b] at a
    | succ k ih =>
      intro t z ht a b
      cases w : evol x t (z - 1) with
      | false => exact ⟨0, z, rfl, b, w⟩
      | true =>
        obtain ⟨n, y, e, h⟩ := ih t (z - 1) ht
          (by rw [show z - 1 - (k : Int) = z - (k + 1 : Nat) by omega]; exact a) w
        refine ⟨1 + n, y, ?_, h⟩
        rw [iter_add]
        show iter _ (stop x T (t, z)) n = _
        rw [show stop x T (t, z) = (t, z - 1) by simp [stop, w]]; exact e
  have down : ∀ (d : Nat) (q : Cell), q.1 + d = T → Black x q →
      ∃ n y, iter (stop x T) q n = (T, y) ∧ evol x T y = true ∧ evol x T (y - 1) = false := by
    intro d
    induction d with
    | zero =>
      rintro ⟨t, z⟩ ht hq
      obtain rfl : t = T := by simpa using ht
      obtain ⟨y, hy, w⟩ := white t (Nat.le_refl _) z
      exact left (z - y).toNat t z (Nat.le_refl _)
        (by rw [show z - ((z - y).toNat : Int) = y by omega]; exact w) hq
    | succ d ih =>
      rintro ⟨t, z⟩ ht hq
      simp only at ht
      obtain ⟨v, hv, w⟩ := white t (by omega) z
      obtain ⟨n, y, e, b, g⟩ :=
        left (z - v).toNat t z (by omega)
          (by rw [show z - ((z - v).toNat : Int) = v by omega]; exact w) hq
      obtain ⟨m, u, f, h⟩ := ih (t + 1, y) (by simp only; omega)
        (by show evol x (t + 1) y = true; rw [below b, g]; rfl)
      refine ⟨n + (1 + m), u, ?_, h⟩
      rw [iter_add, e, iter_add]
      show iter _ (stop x T (t, y)) m = _
      rw [show stop x T (t, y) = (t + 1, y) by simp [stop, g, show t < T by omega]]; exact f
  obtain ⟨n, y, e, h⟩ := down (T - p.1) p (by omega) hp
  have l := linked_iter (S := fun q => Black x q ∧ q.1 ≤ T) (fun q hq => stop_go q hq) ⟨hp, hT⟩ n
  rw [e] at l
  refine ⟨y, h, l, fun z hz k => ?_⟩
  obtain ⟨m, r, c⟩ := meet_of_linked (fun a b ha hb => stop_join a b ha hb) (l.symm.trans k)
  rw [fixed y h.2, fixed z hz.2] at c
  exact (congrArg Prod.snd c).symm

/-! ### Convexity -/

private theorem level (p : Cell) : ∀ n, ((strike x p n).1 : Int) - (strike x p n).2 = p.1 - p.2 + n
  | 0 => by simp [strike]
  | n + 1 => by
    have := level p n
    show ((next x (strike x p n)).1 : Int) - (next x (strike x p n)).2 = _
    unfold next; split <;> simp only <;> omega

private theorem row_bounds (p : Cell) : ∀ n, p.1 ≤ (strike x p n).1 ∧ (strike x p n).1 ≤ p.1 + n
  | 0 => by simp [strike]
  | n + 1 => by
    have := row_bounds p n
    show p.1 ≤ (next x (strike x p n)).1 ∧ (next x (strike x p n)).1 ≤ _
    unfold next; split <;> simp only <;> omega

/-- Strikes on one antidiagonal keep their order. -/
private theorem order {p q : Cell} (l : (p.1 : Int) - p.2 = q.1 - q.2) (h : p.1 ≤ q.1) :
    ∀ n, (strike x p n).1 ≤ (strike x q n).1
  | 0 => h
  | n + 1 => by
    have ih := order l h n
    have a := level (x := x) p n
    have b := level (x := x) q n
    have := row_bounds (x := x) (strike x p n) 1
    have := row_bounds (x := x) (strike x q n) 1
    by_cases e : (strike x p n).1 = (strike x q n).1
    · have : strike x p n = strike x q n := Prod.ext e (by omega)
      show (next x _).1 ≤ (next x _).1
      rw [this]; exact Nat.le_refl _
    · simp only [strike] at *; omega

/-- Clusters are convex: if `p` and `q` are in one cluster and the black cell `m` lies weakly below
and to the right of `p`, and weakly above and to the left of `q`, then `m` is in it too. With `p.2 =
q.2` this says that the black cells which a cluster has in a column are consecutive black cells of
that column; with `p.1 = q.1`, the same for a row. -/
theorem cluster_convex {p m q : Cell} (h : Linked (Black x) p q) (hm : Black x m)
    (r₁ : p.1 ≤ m.1) (c₁ : p.2 ≤ m.2) (r₂ : m.1 ≤ q.1) (c₂ : m.2 ≤ q.2) : Linked (Black x) p m := by
  have hp := h.head
  have hq := h.last
  -- in the order of rows, the strike of the cell above and to the left is never below
  have squeeze : ∀ {a b : Cell}, a.1 ≤ b.1 → a.2 ≤ b.2 → ∀ i j : Nat,
      (a.1 : Int) - a.2 + i = b.1 - b.2 + j → (strike x a i).1 ≤ (strike x b j).1 := by
    intro a b hr hc i j hl
    by_cases s : (a.1 : Int) - a.2 ≤ b.1 - b.2
    · obtain ⟨d, rfl⟩ : ∃ d, i = d + j := ⟨i - j, by omega⟩
      rw [strike_add]
      have := level (x := x) a d
      have := row_bounds (x := x) a d
      have := row_bounds (x := x) a (d + j)
      exact order (by omega) (by omega) j
    · obtain ⟨d, rfl⟩ : ∃ d, j = d + i := ⟨j - i, by omega⟩
      rw [strike_add]
      have := level (x := x) b d
      have := row_bounds (x := x) b d
      exact order (by omega) (by omega) i
  obtain ⟨i, j, e⟩ := (linked_iff_meet hp hq).1 h
  have li := level (x := x) p i
  have lj := level (x := x) q j
  -- run both far enough for the strike from `m` to have a cell on the same antidiagonal
  obtain ⟨k, n, hk⟩ : ∃ k n : Nat, (p.1 : Int) - p.2 + (i + k : Nat) = m.1 - m.2 + n :=
    ⟨((m.1 : Int) - m.2 - (p.1 - p.2) - i).toNat, ((p.1 : Int) - p.2 + i - (m.1 - m.2)).toNat, by omega⟩
  have e' : strike x p (i + k) = strike x q (j + k) := by rw [strike_add, strike_add, e]
  rw [e] at li
  have s₁ := squeeze r₁ c₁ (i + k) n hk
  have s₂ := squeeze r₂ c₂ n (j + k) (by omega)
  have a := level (x := x) p (i + k)
  have b := level (x := x) m n
  rw [← e'] at s₂
  exact (linked_iff_meet hp hm).2 ⟨i + k, n, Prod.ext (by omega) (by omega)⟩

/-! ### Every strike goes west -/

section LeftWhite
variable {lo : Int} (hleft : ∀ p, p < lo → x p = false)
include hleft

/-- From a row with a white left half, every strike crosses every column to its west. With
`cluster_convex` the black cells of a column split into blocks of consecutive ones, one block for
each cluster with a cell at or east of it. -/
theorem reaches_column {p : Cell} (hp : Black x p) {c : Int} (hc : c ≤ p.2) :
    ∃ n, (strike x p n).2 = c := by
  -- a strike held in one column for ever would alternate black and white columns all the way west
  have leaves : ∀ q : Cell, Black x q → ∃ n, (strike x q n).2 = q.2 - 1 := by
    intro q hq
    apply Classical.byContradiction; intro no
    have stay : ∀ n, strike x q n = (q.1 + n, q.2) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        have g : ¬evol x (q.1 + n) (q.2 - 1) = true := fun g => no ⟨n + 1, by
          show (next x _).2 = _
          rw [ih]; simp [next, g]⟩
        show next x _ = _
        rw [ih]; simp [next, g]; omega
    have col : ∀ n, evol x (q.1 + n) q.2 = true := fun n => by
      have := strike_black hq n; rwa [stay] at this
    have alt : ∀ j : Nat, (∀ n, evol x (q.1 + n) (q.2 - 2 * j) = true) := by
      intro j
      induction j with
      | zero => simpa using col
      | succ j ih =>
        have w : ∀ n, evol x (q.1 + n) (q.2 - 2 * j - 1) = false := fun n => by
          have := below (ih n)
          rw [show q.1 + n + 1 = q.1 + (n + 1) by omega, ih] at this
          simpa using this.symm
        intro n
        have := Rule30FiniteConfigs.evol_left x (q.1 + n) (q.2 - 2 * j - 1)
        rw [show q.1 + n + 1 = q.1 + (n + 1) by omega, w, w,
          show q.2 - 2 * (j : Int) - 1 + 1 = q.2 - 2 * j by omega, ih] at this
        rw [show q.2 - 2 * ((j + 1 : Nat) : Int) = q.2 - 2 * j - 1 - 1 by omega, this]; rfl
    have := alt (q.2 - lo + q.1 + 1).toNat 0
    rw [Nat.add_zero, Rule30FiniteConfigs.evol_eq_false_of_lt hleft _ _ (by omega)] at this
    contradiction
  have go : ∀ k : Nat, ∃ n, (strike x p n).2 = p.2 - k := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp [strike]⟩
    | succ k ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨m, hm⟩ := leaves _ (strike_black hp n)
      exact ⟨n + m, by rw [strike_add, hm, hn]; omega⟩
  obtain ⟨n, hn⟩ := go (p.2 - c).toNat
  exact ⟨n, by omega⟩

end LeftWhite

/-! ### The turns are the cells to the left -/

/-- The `n`-th turn of the strike from column `a` of row 0: `true` for a step left, `false` for a
step down. -/
def turn (x : Int → Bool) (a : Int) (n : Nat) : Bool :=
  evol x (strike x (0, a) n).1 ((strike x (0, a) n).2 - 1)

private theorem agree {x y : Int → Bool} {t : Nat} {z : Int} (h : ∀ i, z - t ≤ i → x i = y i) :
    evol x t z = evol y t z :=
  Rule30LightCone.evol_window fun q hq _ => h q hq

/-- Rows that agree from `a - n` on have the same strike for `n` steps. -/
private theorem same_strike {x y : Int → Bool} {a : Int} :
    ∀ n : Nat, (∀ i, a - n ≤ i → x i = y i) → strike x (0, a) n = strike y (0, a) n
  | 0, _ => rfl
  | n + 1, h => by
    have ih := same_strike (x := x) (y := y) (a := a) n fun i hi => h i (by omega)
    have l := level (x := x) (0, a) n
    show next x _ = next y _
    rw [ih] at l ⊢
    generalize strike y (0, a) n = q at l
    simp only at l
    have e : evol x q.1 (q.2 - 1) = evol y q.1 (q.2 - 1) := agree fun i hi => h i (by omega)
    unfold next; rw [e]

private theorem turn_iff {x y : Int → Bool} {a : Int} {n : Nat} (h : ∀ i, a - n ≤ i → x i = y i) :
    turn x a n = turn y a n ↔ x (a - n - 1) = y (a - n - 1) := by
  have l := level (x := x) (0, a) n
  unfold turn
  rw [← same_strike n h]
  generalize strike x (0, a) n = q at l
  simp only at l
  rw [show a - n - 1 = q.2 - 1 - q.1 by omega]
  constructor
  · intro e
    apply Classical.byContradiction; intro ne
    have := Rule30LightCone.evol_flip_leftmost (x := x) (x' := y) q.1 (q.2 - 1)
      (fun i hi _ => (h i (by omega)).symm) (by revert ne; cases x _ <;> cases y _ <;> simp)
    rw [e] at this; revert this; cases evol y q.1 (q.2 - 1) <;> simp
  · intro e
    refine agree fun i hi => ?_
    by_cases s : i = q.2 - 1 - q.1
    · rw [s]; exact e
    · exact h i (by omega)

/-- Fix the cells from `a` on, with any colours. The first `n` turns of the strike from `a` and the
`n` cells to the left of `a` determine each other. So over independent fair bits on the left the
turns are independent fair bits. -/
theorem turns_agree_iff {x y : Int → Bool} {a : Int} (h : ∀ i, a ≤ i → x i = y i) :
    ∀ n : Nat, (∀ m, m < n → turn x a m = turn y a m) ↔ ∀ i, a - n ≤ i → i < a → x i = y i
  | 0 => ⟨fun _ i _ _ => by omega, fun _ m _ => by omega⟩
  | n + 1 => by
    have ih := turns_agree_iff h n
    have all : (∀ i, a - n ≤ i → i < a → x i = y i) → ∀ i, a - n ≤ i → x i = y i := fun k i hi => by
      by_cases s : a ≤ i
      · exact h i s
      · exact k i hi (by omega)
    constructor
    · intro t i lo hi
      have k := all (ih.1 fun m hm => t m (by omega))
      by_cases s : i = a - n - 1
      · rw [s]; exact (turn_iff k).1 (t n (by omega))
      · exact k i (by omega)
    · intro c m hm
      have k : ∀ i, a - n ≤ i → i < a → x i = y i := fun i lo hi => c i (by omega) hi
      by_cases s : m = n
      · rw [s]; exact (turn_iff (all k)).2 (c _ (by omega) (by omega))
      · exact ih.2 k m (by omega)

/-- The row built cell by cell to the left of `a` so that the turns are `w`. -/
private def build (r : Int → Bool) (a : Int) (w : Nat → Bool) : Nat → Int → Bool
  | 0 => r
  | n + 1 => fun i => if i = a - n - 1 then xor (build r a w n i) (xor (turn (build r a w n) a n) (w n))
      else build r a w n i

/-- For every row `r` and every sequence `w` of turns exactly one row agrees with `r` from `a` on
and has the turns `w` for ever. -/
theorem turns_realize (r : Int → Bool) (a : Int) (w : Nat → Bool) :
    ∃ x : Int → Bool, (∀ i, a ≤ i → x i = r i) ∧ (∀ n, turn x a n = w n) ∧
      ∀ y : Int → Bool, (∀ i, a ≤ i → y i = r i) → (∀ n, turn y a n = w n) → y = x := by
  have keep : ∀ (d n : Nat) i, a - n ≤ i → build r a w (n + d) i = build r a w n i := by
    intro d n i hi
    induction d with
    | zero => rfl
    | succ d ih => rw [← ih]; exact ite_eq_right (show ¬i = a - (n + d : Nat) - 1 by omega)
  let x : Int → Bool := fun i => build r a w (a - i).toNat i
  have near : ∀ (n : Nat) i, a - n ≤ i → x i = build r a w n i := by
    intro n i hi
    show build r a w (a - i).toNat i = _
    rw [← keep (n - (a - i).toNat) (a - i).toNat i (by omega),
      show (a - i).toNat + (n - (a - i).toNat) = n by omega]
  have right : ∀ i, a ≤ i → x i = r i := fun i hi => near 0 i (by simpa using hi)
  have good : ∀ n, turn x a n = w n := by
    intro n
    have here : x (a - n - 1) =
        xor (build r a w n (a - n - 1)) (xor (turn (build r a w n) a n) (w n)) := by
      rw [near (n + 1) _ (by omega)]; show (if _ then _ else _) = _; rw [ite_eq_left rfl]
    have t := turn_iff (x := x) (y := build r a w n) (n := n) fun i hi => near n i hi
    rw [here] at t
    revert t
    cases turn x a n <;> cases turn (build r a w n) a n <;> cases w n <;>
      cases build r a w n (a - n - 1) <;> simp
  refine ⟨x, right, good, fun y hr hw => funext fun i => ?_⟩
  by_cases s : a ≤ i
  · rw [hr i s, right i s]
  · exact (turns_agree_iff (fun i hi => (hr i hi).trans (right i hi).symm) (a - i).toNat).1
      (fun m _ => (hw m).trans (good m).symm) i (by omega) (by omega)

/-! ### White wheels -/

/-- The strike cannot step over a left diagonal that stays white, as each step moves it by one
diagonal. -/
private theorem side {J : Int} {p : Cell} (hp : Black x p)
    (white : ∀ t : Nat, p.1 ≤ t → evol x t (J - t) = false) (n : Nat) :
    ((p.1 : Int) + p.2 < J ↔ ((strike x p n).1 : Int) + (strike x p n).2 < J) := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [ih]
    have off : ∀ m, ((strike x p m).1 : Int) + (strike x p m).2 ≠ J := by
      intro m e
      have b := strike_black hp m
      unfold Black at b
      rw [show (strike x p m).2 = J - (strike x p m).1 by omega, white _ (row_bounds p m).1] at b
      contradiction
    have a := off n
    have b := off (n + 1)
    show _ ↔ ((next x (strike x p n)).1 : Int) + (next x (strike x p n)).2 < J
    change ((next x (strike x p n)).1 : Int) + (next x (strike x p n)).2 ≠ J at b
    unfold next at b ⊢
    split at b <;> split <;> simp only at * <;> first | omega | contradiction

/-- A left diagonal that is white from row `T` on is a wall: black cells of later rows on its two
sides are never in one cluster. -/
theorem wheel_separates {J : Int} {T : Nat} (white : ∀ t : Nat, T ≤ t → evol x t (J - t) = false)
    {p q : Cell} (hp : T ≤ p.1) (hq : T ≤ q.1) (west : (p.1 : Int) + p.2 < J) (east : J ≤ q.1 + q.2) :
    ¬Linked (Black x) p q := by
  intro h
  obtain ⟨m, n, e⟩ := (linked_iff_meet h.head h.last).1 h
  have a := (side h.head (fun t ht => white t (by omega)) m).1 west
  have b := (side h.last (fun t ht => white t (by omega)) n).2
  rw [← e] at b
  have := b a; omega

section LeftEdge
variable {lo : Int} (hleft : ∀ p, p < lo → x p = false) (hlo : x lo = true)
include hleft hlo

/-- White walls with a black diagonal two places east of them occur beyond any index. -/
private theorem walls (k : Nat) : ∃ j T, k ≤ j ∧
    ∀ t : Nat, T ≤ t → evol x t (lo + j - t) = false ∧ evol x t (lo + j + 2 - t) = true := by
  have law := Rule30AgedLeftDiagonals.Ld_recurrence hleft
  obtain ⟨d, hd, h0, clocks, same⟩ := Rule30ClockReach.recurrent_copy law
    (by simpa [Ld, evol] using hlo)
  obtain ⟨j, hj, w, b⟩ := Rule30RootedWhiteReturns.unbounded_anchors hd h0 clocks k
  refine ⟨j, 2 ^ (j + 2), hj, fun t ht => ⟨?_, ?_⟩⟩
  · have := (same j).2 t (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) ht)
    rw [w] at this
    rw [this, Ld]; congr 1; omega
  · have := (same (j + 2)).2 t ht
    rw [b] at this
    rw [this, Ld]; congr 1; omega

/-- A row with a leftmost black cell has infinitely many clusters. There are black cells `f 0, f 1,
...` in different clusters and walls `A 0 < A 1 < ...` such that the strike of `f i` stays strictly
between the left diagonals `A i` and `A (i + 1)` for ever, so it runs west at one cell a row up to a
bounded error. -/
theorem infinitely_many_clusters : ∃ (f : Nat → Cell) (A : Nat → Int), (∀ i, A i < A (i + 1)) ∧
    (∀ i, Black x (f i) ∧ ∀ n, A i < (strike x (f i) n).1 + (strike x (f i) n).2 ∧
      ((strike x (f i) n).1 : Int) + (strike x (f i) n).2 < A (i + 1)) ∧
    ∀ i j, i ≠ j → ¬Linked (Black x) (f i) (f j) := by
  have pick : ∀ k, ∃ v : Nat × Nat, k ≤ v.1 ∧ ∀ t : Nat, v.2 ≤ t →
      evol x t (lo + v.1 - t) = false ∧ evol x t (lo + v.1 + 2 - t) = true := fun k => by
    obtain ⟨j, T, h⟩ := walls hleft hlo k; exact ⟨(j, T), h⟩
  let g : Nat → Nat × Nat := fun k => Classical.choose (pick k)
  have hg : ∀ k, _ := fun k => Classical.choose_spec (pick k)
  let a : Nat → Nat × Nat := fun i => Nat.rec (g 0) (fun _ v => g (v.1 + 3)) i
  have ha : ∀ i, ∀ t : Nat, (a i).2 ≤ t →
      evol x t (lo + (a i).1 - t) = false ∧ evol x t (lo + (a i).1 + 2 - t) = true := by
    intro i; cases i with
    | zero => exact (hg 0).2
    | succ i => exact (hg ((a i).1 + 3)).2
  have gap : ∀ i, (a i).1 + 3 ≤ (a (i + 1)).1 := fun i => (hg ((a i).1 + 3)).1
  let A : Nat → Int := fun i => lo + (a i).1
  let s : Nat → Nat := fun i => (a i).2 + (a (i + 1)).2
  let f : Nat → Cell := fun i => (s i, A i + 2 - s i)
  have up : ∀ i, A i + 3 ≤ A (i + 1) := fun i => by have := gap i; simp only [A]; omega
  have black : ∀ i, Black x (f i) := fun i => (ha i (s i) (Nat.le_add_right _ _)).2
  have hold : ∀ i n, A i < (strike x (f i) n).1 + (strike x (f i) n).2 ∧
      ((strike x (f i) n).1 : Int) + (strike x (f i) n).2 < A (i + 1) := by
    intro i n
    have u := up i
    have w := side (J := A i) (black i)
      (fun t ht => (ha i t (Nat.le_trans (Nat.le_add_right _ _) ht)).1) n
    have e := side (J := A (i + 1)) (black i)
      (fun t ht => (ha (i + 1) t (Nat.le_trans (Nat.le_add_left _ _) ht)).1) n
    have ne : ((strike x (f i) n).1 : Int) + (strike x (f i) n).2 ≠ A i := by
      intro e
      have b := strike_black (black i) n
      unfold Black at b
      rw [show (strike x (f i) n).2 = lo + (a i).1 - (strike x (f i) n).1 by simp only [A] at e; omega,
        (ha i _ (Nat.le_trans (Nat.le_add_right _ _) (row_bounds (f i) n).1)).1] at b
      contradiction
    have c : ((f i).1 : Int) + (f i).2 = A i + 2 := by simp only [f]; omega
    rw [c] at w e
    omega
  have mono : ∀ i j, i < j → A (i + 1) ≤ A j := by
    intro i j h
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases e : i = j
      · rw [e]; exact Int.le_refl _
      · have := ih (by omega); have := up j; omega
  have apart : ∀ i j, i < j → ¬Linked (Black x) (f i) (f j) := by
    intro i j h l
    obtain ⟨m, n, e⟩ := (linked_iff_meet (black i) (black j)).1 l
    have := (hold i m).2; have := (hold j n).1; have := mono i j h
    rw [e] at *; omega
  refine ⟨f, A, fun i => by have := up i; omega, fun i => ⟨black i, hold i⟩, fun i j h => ?_⟩
  by_cases s : i < j
  · exact apart i j s
  · exact fun l => apart j i (by omega) l.symm

omit hlo in
/-- A strike that keeps within a bounded distance of a left diagonal repeats exactly in the end: `2
* q` steps later it is `q` rows down and `q` cells west. -/
theorem bounded_strike_periodic {p : Cell} (hp : Black x p) {B : Int}
    (bound : ∀ n, ((strike x p n).1 : Int) + (strike x p n).2 ≤ B) :
    ∃ m q : Nat, 0 < q ∧ ∀ k,
      strike x p (m + k + 2 * q) = ((strike x p (m + k)).1 + q, (strike x p (m + k)).2 - q) := by
  have law := Rule30AgedLeftDiagonals.Ld_recurrence hleft
  let b := (B - lo).toNat
  let P := 2 ^ b
  have hP : 0 < P := Nat.two_pow_pos _
  -- the environment of the strike repeats with period `P`
  have env : ∀ (c : Nat) t z, P ≤ t → t + z ≤ B →
      evol x (t + c * P) (z - (c * P : Nat)) = evol x t z := by
    intro c t z ht hz
    by_cases s : z < lo - t
    · rw [Rule30FiniteConfigs.evol_eq_false_of_lt hleft _ _ s,
        Rule30FiniteConfigs.evol_eq_false_of_lt hleft _ _ (by omega)]
    · obtain ⟨j, hj⟩ : ∃ j : Nat, z = lo - t + j := ⟨(z - lo + t).toNat, by omega⟩
      have jb : j ≤ b := by simp only [b]; omega
      have per := Rule30AgedLeftDiagonals.uniform_period law j
      have dvd : 2 ^ j * 2 ^ (b - j) = P := by rw [← Nat.pow_add]; congr 1; omega
      have hj' : 2 ^ j ≤ P := Nat.pow_le_pow_right (by decide) jb
      have := Rule30AgedLeftDiagonals.period_mul per (2 ^ (b - j) * c) t (by omega)
      rw [show 2 ^ (b - j) * c * 2 ^ j = c * P by rw [← dvd]; ac_rfl] at this
      simp only [Ld] at this
      rw [hj, ← this]; congr 1; omega
  have white : ∀ n, lo ≤ (strike x p n).1 + (strike x p n).2 := by
    intro n
    apply Classical.byContradiction; intro s
    have b := strike_black hp n
    unfold Black at b
    rw [Rule30FiniteConfigs.evol_eq_false_of_lt hleft _ _ (by omega)] at b
    contradiction
  have move : ∀ (c n m : Nat), P ≤ (strike x p n).1 →
      strike x p m = ((strike x p n).1 + c * P, (strike x p n).2 - (c * P : Nat)) → ∀ k,
      strike x p (m + k) =
        ((strike x p (n + k)).1 + c * P, (strike x p (n + k)).2 - (c * P : Nat)) := by
    intro c n m hn e k
    induction k with
    | zero => exact e
    | succ k ih =>
      show next x (strike x p (m + k)) =
        ((next x (strike x p (n + k))).1 + _, (next x (strike x p (n + k))).2 - _)
      have r := (row_bounds (x := x) (strike x p n) k).1
      rw [← strike_add] at r
      have v := env c (strike x p (n + k)).1 ((strike x p (n + k)).2 - 1) (Nat.le_trans hn r)
        (by have := bound (n + k); omega)
      rw [ih]; unfold next; simp only
      rw [show (strike x p (n + k)).2 - ((c * P : Nat) : Int) - 1 =
        (strike x p (n + k)).2 - 1 - (c * P : Nat) by omega, v]
      split
      · rfl
      · exact Prod.ext (Nat.add_right_comm _ _ _) rfl
  -- two late cells of the strike agree in their diagonal and in their row modulo `P`
  let start : Nat := (2 * P + p.1 + p.2.natAbs + lo.natAbs + p.1)
  have late : ∀ n, start ≤ n → P ≤ (strike x p n).1 := by
    intro n hn
    have := level (x := x) p n; have := white n
    simp only [start] at hn; omega
  let code : Nat → Nat := fun i =>
    (((strike x p (start + i)).1 + (strike x p (start + i)).2 - lo).toNat) * P +
    (strike x p (start + i)).1 % P
  have small : ∀ i, code i < (b + 1) * P := by
    intro i
    have r := Nat.mod_lt (strike x p (start + i)).1 hP
    have w := white (start + i); have u := bound (start + i)
    have : (((strike x p (start + i)).1 + (strike x p (start + i)).2 - lo).toNat + 1) * P ≤
        (b + 1) * P :=
      Nat.mul_le_mul_right _ (by simp only [b]; omega)
    rw [Nat.add_mul _ 1, Nat.one_mul] at this
    simp only [code]; omega
  obtain ⟨i, j, hij, e⟩ : ∃ i j, i < j ∧ code i = code j := by
    apply Classical.byContradiction; intro no
    have := Rule30LeftUnbounded.pigeonhole ((b + 1) * P) ((b + 1) * P + 1) code (fun i _ => small i)
      (fun i j _ _ e => by
      by_cases s : i < j
      · exact absurd ⟨i, j, s, e⟩ no
      · by_cases s' : j < i
        · exact absurd ⟨j, i, s', e.symm⟩ no
        · omega)
    omega
  have e₁ := congrArg (· / P) e
  have e₂ := congrArg (· % P) e
  simp only [code] at e₁ e₂
  rw [Nat.mul_comm _ P, Nat.mul_comm _ P, Nat.mul_add_div hP, Nat.mul_add_div hP,
    Nat.div_eq_of_lt (Nat.mod_lt _ hP), Nat.div_eq_of_lt (Nat.mod_lt _ hP)] at e₁
  rw [Nat.mul_comm _ P, Nat.mul_comm _ P, Nat.mul_add_mod, Nat.mul_add_mod,
    Nat.mod_mod, Nat.mod_mod] at e₂
  have li := level (x := x) p (start + i); have lj := level (x := x) p (start + j)
  have wi := white (start + i); have wj := white (start + j)
  have le : (strike x p (start + i)).1 ≤ (strike x p (start + j)).1 := by omega
  obtain ⟨c, hc⟩ : ∃ c, (strike x p (start + j)).1 = (strike x p (start + i)).1 + c * P := by
    refine ⟨(strike x p (start + j)).1 / P - (strike x p (start + i)).1 / P, ?_⟩
    have h1 := Nat.div_add_mod (strike x p (start + i)).1 P
    have h2 := Nat.div_add_mod (strike x p (start + j)).1 P
    have h3 := Nat.div_le_div_right (c := P) le
    rw [Nat.sub_mul, Nat.mul_comm _ P, Nat.mul_comm _ P]
    have := Nat.mul_le_mul_left P h3
    omega
  have step := move c (start + i) (start + j) (late _ (Nat.le_add_right _ _)) (Prod.ext hc (by omega))
  refine ⟨start + i, c * P, by omega, fun k => ?_⟩
  rw [show start + i + k + 2 * (c * P) = start + j + k by omega]
  exact step k

/-- The cluster of such a strike has only finitely many cells in any column. So if a column is black
infinitely often and every strike is bounded in this sense, infinitely many clusters cross that
column. -/
theorem bounded_strike_leaves_columns {p : Cell} (hp : Black x p) {B : Int}
    (bound : ∀ n, ((strike x p n).1 : Int) + (strike x p n).2 ≤ B) (c : Int) :
    ∃ T : Nat, ∀ t, T ≤ t → ¬Linked (Black x) p (t, c) := by
  obtain ⟨j, T, hj, w⟩ := walls hleft hlo (B - lo + 1).toNat
  refine ⟨T + (lo + j - c).toNat, fun t ht l => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, T ≤ (strike x p n).1 := by
    refine ⟨2 * T + p.1 + p.2.natAbs + B.natAbs + lo.natAbs + p.1, ?_⟩
    apply Classical.byContradiction; intro s
    have a := level (x := x) p (2 * T + p.1 + p.2.natAbs + B.natAbs + lo.natAbs + p.1)
    have b := strike_black hp (2 * T + p.1 + p.2.natAbs + B.natAbs + lo.natAbs + p.1)
    unfold Black at b
    rw [Rule30FiniteConfigs.evol_eq_false_of_lt hleft _ _ (by omega)] at b
    contradiction
  have := bound n
  exact wheel_separates (J := lo + j) (T := T) (fun t ht => (w t ht).1) hn
    (by simp only; omega) (by omega) (by simp only; omega) ((linked_strike hp n).symm.trans l)

end LeftEdge
end Rule30Strikes

end Rule30Submission
