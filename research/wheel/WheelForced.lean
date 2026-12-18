module

public import WheelPairTrace
public import WheelBlackBand
public import WheelDrop

/-!
R243. A forced continuation has white reconstructed bits at the probe positions.
The conclusions explicitly locate a black *outside* those positions.
Two sufficient tests are independent: comparisons of two different schedules
on a single cut, and a near-repeat in a single schedule.
-/
@[expose] public section
namespace WheelPair128
open Ruliology.CellularAutomata
open Rule30ZeroBoundary (recon lam zrow zrow_lam zrow_succ recon_local history_eq_recon)
open Rule30ZeroBoundary.IntegerForm (rowOfNat zrow_rowOfNat_col1)
open Rule30PeriodTwoSwapBlocks (canonical canonical_spec initial initial_of_canonical Top)
open Rule30GE2Returns (trace)

/-- Forced from the beginning of block n. -/
def Forced (a : Nat → Bool) (n : Nat) : Prop :=
  ∀ k ≥ n, initial (tape a) (128*k+78) = false

/-- A finite witness among the other 127 positions, before depth N. -/
def Other (a : Nat → Bool) (n N : Nat) : Prop :=
  ∃ i, 128*n ≤ i ∧ i < N ∧ i % 128 ≠ 78 ∧ initial (tape a) i = true

theorem other_of_black {a : Nat → Bool} {n N i : Nat}
    (forced : Forced a n) (lo : 128*n ≤ i) (hi : i < N)
    (black : initial (tape a) i = true) : Other a n N := by
  refine ⟨i, lo, hi, ?_, black⟩
  intro h
  have e := forced (i/128) (by omega)
  rw [show 128*(i/128)+78 = i by omega, black] at e
  contradiction

theorem seed_initial (u : Nat → Bool) (i : Nat) : lam u (i+1) = initial u i := by
  let x := canonical u (i+1)
  have h : (∀ t < i+1, trace x t = u t) := (canonical_spec u _).2
  have e := recon_local (a := u) (b := fun s => zrow (rowOfNat x) s 1) (i+1) 0 (by
    intro j hj
    rw [Nat.zero_add, zrow_rowOfNat_col1]
    exact (h j hj).symm)
  rw [← history_eq_recon] at e
  rw [initial_of_canonical u (N := i+1) (by omega)]
  exact e

theorem other_of_drop {a : Nat → Bool} {v : Nat → Bool} {n j t : Nat}
    (forced : Forced a n) (drop : WheelDrop.Drop (tape a) v j t)
    (late : 128*n+t ≤ j) : Other a n (j+t+1) := by
  obtain ⟨i, hi, hi', black⟩ := (WheelDrop.drop_hits drop).1
  exact other_of_black forced (by omega) (by omega) ((seed_initial _ i).symm.trans black)

/-- Black at depth j: either two cells farther out already black, or one out next tick.
Each move advances the diagonal label t+j by two and never decreases j-t. -/
private theorem path (u : Nat → Bool) (b : Nat) :
    ∀ j t : Nat, zrow u t (j+1) = true →
    ∃ i s, j+s ≤ i+t ∧ i+s = j+t+2*b ∧ zrow u s (i+1) = true := by
  induction b with
  | zero => intro j t h; exact ⟨j,t,by omega,by omega,h⟩
  | succ b ih =>
    intro j t h
    cases e : zrow u t (j+3) with
    | true =>
      obtain ⟨i,s,lo,eq,black⟩ := ih (j+2) t e
      exact ⟨i,s,by omega,by omega,black⟩
    | false =>
      have next : zrow u (t+1) (j+2) = true := by
        rw [zrow_succ, h, e]
        simp
      obtain ⟨i,s,lo,eq,black⟩ := ih (j+1) (t+1) next
      exact ⟨i,s,by omega,by omega,black⟩

/-- First differing choice exactly tracks the first differing probe. -/
theorem probe_iff {a b : Nat → Bool} {k : Nat} (pref : ∀ j < k, a j = b j) :
    initial (tape a) (128*k+78) = initial (tape b) (128*k+78) ↔ a k = b k := by
  rw [initial_of_canonical _ (N := 128*k+79) (by omega),
      initial_of_canonical _ (N := 128*k+79) (by omega)]
  exact choice_bit (fun t ht => (canonical_spec _ _).2 t (by omega))
    (fun t ht => (canonical_spec _ _).2 t (by omega)) pref

theorem forced_unique {a b : Nat → Bool} {n : Nat}
    (fa : Forced a n) (fb : Forced b n) (pref : ∀ j < n, a j = b j) : a = b := by
  funext k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : k < n
    · exact pref k h
    · exact (probe_iff ih).mp ((fa k (by omega)).trans (fb k (by omega)).symm)

/-- Build one total order. From k=n, provisionally take XY. If that leaves
the probe black, switch to YX. Bits later than k cannot change this test. -/
noncomputable def force (a : Nat → Bool) (n : Nat) (k : Nat) : Bool :=
  if k < n then a k else
    initial (tape (fun i => if _h : i < k then force a n i else false)) (128*k+78)
termination_by k

theorem force_spec (a : Nat → Bool) (n : Nat) :
    (∀ k < n, force a n k = a k) ∧ Forced (force a n) n := by
  constructor
  · intro k hk
    rw [force, ite_eq_left hk]
  · intro k hk
    let b := fun i => if i < k then force a n i else false
    have prev (i : Nat) (h : i < k) : force a n i = b i := (ite_eq_left h).symm
    have key := probe_iff (k := k) prev
    have eq : force a n k = initial (tape b) (128*k+78) := by
      rw [force, ite_eq_right (by omega : ¬ k < n)]
      rfl
    rw [eq, show b k = false by simp [b]] at key
    cases e : initial (tape b) (128*k+78) <;> rw [e] at key <;>
      cases f : initial (tape (force a n)) (128*k+78) <;> simp_all

/-- Universal success is exactly infinite western support for every order. -/
theorem question_iff :
    (∀ a n, Forced a n → ∃ N, Other a n N) ↔
    (∀ a, ¬ ∃ X, ∀ t, trace X t = tape a t) := by
  constructor
  · intro h a ex
    obtain ⟨W,hw⟩ := (Rule30PeriodTwoSwapBlocks.finite_iff_tail_white (tape a)).mp ex
    obtain ⟨_,i,hi,_,_,on⟩ := h a W (fun k hk => hw _ (by omega))
    rw [hw i (by omega)] at on
    contradiction
  · intro h a n forced
    have notwhite := mt (Rule30PeriodTwoSwapBlocks.finite_iff_tail_white (tape a)).mpr (h a)
    apply Classical.byContradiction
    intro no
    apply notwhite
    refine ⟨128*n, fun j hj => ?_⟩
    cases e : initial (tape a) j with
    | false => rfl
    | true => exact False.elim (no ⟨j+1,other_of_black forced hj (by omega) e⟩)

/-- Only the outward part of ONE matching diagonal of the right parity is needed. -/
theorem other_of_cut {a b : Nat → Bool} {n k r : Nat}
    (forced : Forced a n) (late : n ≤ k)
    (pref : ∀ j < k, a j = b j) (flip : a k ≠ b k)
    (cut : ∀ i s, 128*k+78+s ≤ i → i+s = 128*k+78+2*r →
      recon (tape b) (i+1) s = true → recon (tape a) (i+1) s = true) :
    Other a k (128*k+79+2*r) := by
  let d := 128*k+78
  have diff : initial (tape a) d ≠ initial (tape b) d :=
    fun he => flip ((probe_iff pref).mp he)
  have on : zrow (lam (tape b)) 0 (d+1) = true := by
    change lam (tape b) (d+1) = true
    rw [seed_initial]
    rw [show initial (tape a) d = false from forced k late] at diff
    cases h : initial (tape b) d <;> simp_all only [ne_eq, not_true_eq_false, not_false_eq_true,
      Bool.false_eq_true]
  obtain ⟨i,s,lo,eq,black⟩ := path _ r d 0 on
  rw [zrow_lam] at black
  have hb := cut i s (by unfold d at lo; omega) (by unfold d at eq; omega) black
  obtain ⟨j,l,h,bj⟩ := WheelDrop.hit_of_black (tape a) i s hb
  exact other_of_black (fun u hu => forced u (by omega)) (by unfold d at lo; omega)
    (by unfold d at eq; omega) ((seed_initial _ j).symm.trans bj)

/-- Two p-separated windows of m matching choices share 78 additional ticks. -/
private theorem common_ticks {a : Nat → Bool} {p m : Nat}
    (same : ∀ i < m, a i = a (p+i)) (t : Nat) (ht : t < 128*m+78) :
    tape a t = tape a (128*p+t) := by
  unfold tape
  rw [show (128*p+t)/128 = p+t/128 by omega, show (128*p+t)%128 = t%128 by omega]
  by_cases h : t/128 < m
  · rw [same _ h]
  · exact common_head _ _ ⟨_, by omega⟩

/-- A finite repeat certificate, including repeats shorter than a square. -/
theorem other_of_match {a : Nat → Bool} {n m p d P : Nat}
    (forced : Forced a n) (hP : P = 2^d) (lag : 2*P*P+5*P ≤ 128*p)
    (long : 128*n + 128*p ≤ 128*m + 78 + d)
    (same : ∀ i < m, a i = a (p+i)) :
    Other a n (128*p+128*m+78) := by
  let N := 128*p+128*m+78
  let x := canonical (tape a) N
  have spec : ∀ t < N, trace x t = tape a t := (canonical_spec _ _).2
  have one : tape a 1 = true := by
    have e := tape_pair a 0 1 (by decide)
    rw [show 128*0+1 = 1 by decide] at e
    rw [e]
    cases a 0 <;> cases a (0+1) <;> decide +kernel
  have ne : x ≠ 0 := by
    have h := (spec 1 (by unfold N; omega)).trans one
    intro zero
    rw [zero] at h
    exact absurd h (by decide)
  have top : Top x x.log2 := ⟨Nat.testBit_log2 ne, fun j hj =>
    Nat.testBit_lt_two_pow ((Nat.log2_lt ne).mp hj)⟩
  have bound := WheelBlackBand.match_bound (a:=0) (b:=128*p) (n:=128*m+78) top hP
    (by omega) (by
      intro t ht
      rw [Nat.zero_add, spec t (by unfold N; omega), spec _ (by unfold N; omega)]
      exact common_ticks same t ht)
  have hi : x.log2 < N := (Nat.log2_lt ne).mpr (canonical_spec _ _).1
  exact other_of_black forced (i := x.log2) (by omega) hi
    ((initial_of_canonical (tape a) hi).trans top.1)


/-- Even a square missing s matching blocks is enough, if p is sufficiently
large in terms of n and s. The finite witness ends before the next probe. -/
theorem other_of_short_square {a : Nat → Bool} {n p s : Nat}
    (forced : Forced a n)
    (lag : let P := 2^(128*(n+s)-78); 2*P*P+5*P ≤ 128*p)
    (same : ∀ i < p-s, a i = a (p+i)) :
    Other a n (128*p+128*(p-s)+78) := by
  exact other_of_match (d := 128*(n+s)-78) forced rfl lag (by omega) same

/-- Also applies to matches short of a square by an increasing number s,
as long as the explicit relation with p holds at arbitrarily large n. -/
theorem unbounded_other {a : Nat → Bool} {n : Nat} (forced : Forced a n)
    (windows : ∀ k ≥ n, ∃ p s : Nat,
      (let P := 2^(128*(k+s)-78); 2*P*P+5*P ≤ 128*p) ∧
      ∀ i < p-s, a i = a (p+i)) :
    ∀ B, ∃ j ≥ B, j % 128 ≠ 78 ∧ initial (tape a) j = true := by
  intro B
  obtain ⟨p,s,h,eq⟩ := windows (B+n) (by omega)
  obtain ⟨j,lo,_,outside,black⟩ :=
    other_of_short_square (n:=B+n) (fun k hk => forced k (by omega)) h eq
  exact ⟨j,by omega,outside,black⟩

/-- The survey can compare two schedules even if they take a different
continuation. Only the specified first disagreement and one cut matter. -/
theorem required_disagreement {a b : Nat → Bool} {n k : Nat}
    (forced : Forced a n) (late : n ≤ k)
    (pref : ∀ j < k, a j = b j) (flip : a k ≠ b k)
    (white : ∀ i ≥ 128*n, initial (tape a) i = false) (r : Nat) :
    ∃ i s, 128*k+78+s ≤ i ∧ i+s = 128*k+78+2*r ∧
      recon (tape b) (i+1) s = true ∧ recon (tape a) (i+1) s = false := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨j,lo,_,_,black⟩ := other_of_cut (r := r) forced late pref flip (by
    intro i s h1 h2 on
    cases e : recon (tape a) (i+1) s with
    | false => exact False.elim (hn ⟨i,s,h1,h2,on,e⟩)
    | true => rfl)
  rw [white j (by omega)] at black
  contradiction

end WheelPair128
