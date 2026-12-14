import Births

/-!
The first two changes of the singleton launch corrections all the way west.
Coordinates are physical sites. As in Births, t is the parent time, so the
reported wave is launched at elapsed tick t+1.
-/
namespace FlipComposition.Sources.Front
open Ruliology.CellularAutomata Rule30Jen Rule30Realization

private abbrev leftOnly := flip start (-1)
private abbrev both := flip (flip start 1) (-1)
private abbrev init := addSingle start (single start 1) (-1)

/-- The first two cells of the expanding row. -/
private def tip (z : Row) (p : Int) : Prop :=
  (∀ i : Int, i < p-1 → z i = false) ∧ z (p-1) = true ∧ z p = true

private theorem tip_next {x : Row} {t : Nat} {p : Int} (h : tip (evol x t) p) :
    tip (evol x (t+1)) (p-1) := by
  obtain ⟨empty,one,two⟩ := h
  constructor
  · intro i hi
    simp [evol,rule,empty (i-1) (by omega), empty i (by omega), empty (i+1) (by omega)]
  constructor
  · simp [evol,rule,empty (p-1-1-1) (by omega), empty (p-1-1) (by omega),one]
  · simp [evol,rule,empty (p-1-1) (by omega),one,two]

private theorem seed_tip (t : Nat) (ht : 1 ≤ t) : tip (evol start t) (1-t) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : t = 0
    · subst t
      refine ⟨?_,rfl,rfl⟩
      intro i hi
      simp only [evol, start, rule, show i-1 ≠ 0 by omega,
        show i ≠ 0 by omega, show i+1 ≠ 0 by omega]
      rfl
    · rw [show 1-((t+1:Nat):Int) = 1-(t:Int)-1 by omega]
      exact tip_next (ih (by omega))

/-- Both edited rows have the left prefix 110. Their next bits disagree. -/
private theorem fringe (t : Nat) (ht : 1 ≤ t) : ∀ p : Int, p=1-t →
    tip (evol leftOnly t) (p-1) ∧ tip (evol both t) (p-1) ∧
    evol leftOnly t p = false ∧ evol both t p = false ∧
    evol leftOnly t (p+1) ≠ evol both t (p+1) := by
  induction t with
  | zero => omega
  | succ t ih =>
    intro p hp
    by_cases h : t = 0
    · subst t
      rw [show p=0 by omega]
      refine ⟨⟨?_,rfl,rfl⟩,⟨?_,rfl,rfl⟩,rfl,rfl,by decide⟩
      all_goals
        intro i hi
        simp [evol, leftOnly, both, start, flip, rule,
          show i-1 ≠ -1 by omega, show i ≠ -1 by omega, show i+1 ≠ -1 by omega,
          show i-1 ≠ 0 by omega, show i ≠ 0 by omega, show i+1 ≠ 0 by omega,
          show i-1 ≠ 1 by omega, show i ≠ 1 by omega, show i+1 ≠ 1 by omega]
    · obtain ⟨l,b,l0,b0,ne⟩ := ih (by omega) (p+1) (by omega)
      rw [Int.add_sub_cancel] at l b
      refine ⟨tip_next l, tip_next b, ?_, ?_, ?_⟩
      · simp [evol, rule, l.2.1,l.2.2]
      · simp [evol, rule, b.2.1,b.2.2]
      · simp only [evol, rule, Int.add_sub_cancel, l.2.2, b.2.2, l0, b0]
        revert ne
        cases evol leftOnly t (p+1+1) <;> cases evol both t (p+1+1) <;> decide

/-- Account for the two original impulses before adding later ones. -/
private theorem raw (t : Nat) (i : Int) (hi : i ≤ 1-t) :
    output start both init t i = decide (1 ≤ t ∧ i=1-t) := by
  by_cases ht : t = 0
  · subst t
    simp only [output, total, init, both, addSingle, single, adjacent, dmg, plus, evol, flip]
    by_cases a : i = -1
    · subst i; rfl
    by_cases b : i+1 = -1
    · rw [show i = -2 by omega]; rfl
    simp only [decide_eq_false a, decide_eq_false b, Bool.xor_false]
    cases start i <;> cases start (i+1) <;> cases decide (i=1) <;> cases decide (i+1=1) <;> rfl
  have ht' : 1 ≤ t := by omega
  obtain ⟨l,b,l0,b0,ne⟩ := fringe t ht' (1-t) rfl
  have same : ∀ j : Int, j ≤ 1-t → evol leftOnly t j = evol both t j := by
    intro j hj
    by_cases h : j=1-t
    · rw [h, l0,b0]
    by_cases h : j=1-t-1
    · rw [h, l.2.2, b.2.2]
    by_cases h : j=1-t-1-1
    · rw [h, l.2.1, b.2.1]
    rw [l.1 j (by omega), b.1 j (by omega)]
  have right : single start 1 t i = false := by
    simp only [single,adjacent,(stripe t).2 i (by omega),Bool.false_and]
  change xor (adjacent (total start both t) i)
    (xor (adjacent (total start leftOnly t) i) (single start 1 t i)) = _
  rw [right, Bool.xor_false]
  by_cases h : i=1-t
  · subst i
    rw [decide_eq_true (show 1 ≤ t ∧ (1:Int)-t=1-t by omega)]
    simp only [adjacent, total, plus, l0, b0, (seed_tip t ht').2.2]
    revert ne
    cases evol leftOnly t (1-t+1) <;> cases evol both t (1-t+1) <;>
      cases evol start t (1-t+1) <;> decide
  · simp only [adjacent, total, plus, same i hi, same (i+1) (by omega),
      Bool.xor_self, decide_eq_false (show ¬(1 ≤ t ∧ i=1-t) by omega)]

private theorem cannot_reach (x : Row) (j : Int) (t : Nat) (i : Int) (h : i+t < j) :
    evol (flip x j) t i = evol x t i := by
  induction t generalizing i with
  | zero => simp [evol, flip, show i ≠ j by omega]
  | succ t ih => rw [evol,evol,ih (i-1) (by omega), ih i (by omega), ih (i+1) (by omega)]

/-- A later birth reaches at most the second factor of the adjacent product. -/
private theorem batch_west (x b : Row) (s t : Nat) (i : Int) (st : s ≤ t)
    (hi : i ≤ 1-t) (empty : ∀ j : Int, j < 2-s → b j = false) :
    batch x b s t i = false := by
  have zero : ∀ j : Int, (b j && adjacent (dmg (evol x s) j (t-s)) i) = false := by
    intro j
    by_cases h : j < 2-s
    · rw [empty j h, Bool.false_and]
    · simp only [adjacent,dmg,plus,cannot_reach (evol x s) j (t-s) i (by omega),
        Bool.xor_self,Bool.false_and,Bool.and_false]
  unfold batch
  dsimp only
  generalize List.range _ = ks
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [List.map_cons, List.foldr_cons, ih]
    rw [zero]
    rfl

private theorem clean (n : Nat) : ∀ t : Nat, n ≤ t → ∀ i : Int, i ≤ 1-t →
    past start both init n t i = init t i := by
  induction n with
  | zero => intro t _ i _; rfl
  | succ n ih =>
    intro t ht i hi
    simp only [past,plus]
    rw [ih t (by omega) i hi, batch_west _ _ _ _ _ ht hi, Bool.xor_false]
    intro j hj
    have hx : j ≤ 1-n := by omega
    have e : output start both (past start both init n) n j = output start both init n j := by
      simp only [output,plus,ih n (by omega) j hx]
    rw [e,raw n j hx, decide_eq_false (by omega)]

/-- On the actual first flips, at elapsed tick h=t+1 there is no birth
west of 2-h, and the site 2-h fires on every tick h ≥ 2. -/
theorem west_front (t : Nat) (i : Int) (hi : i ≤ 1-t) :
    pair start (-1) 1 t i = decide (1 ≤ t ∧ i=1-t) := by
  change output start both (past start both init t) t i = _
  rw [← raw t i hi]
  simp only [output,plus,clean t t (by omega) i hi]

def clock (j t : Nat) := pair start (-1) 1 t (2+(t:Int)-j)

/-- At right depth 2m+1 the first nonzero parent time is exactly m. -/
theorem first_contact (m : Nat) (hm : 1 ≤ m) :
    clock (2*m+1) m = true ∧ ∀ t, t < m → clock (2*m+1) t = false := by
  constructor
  · rw [clock,west_front _ _ (by omega), decide_eq_true (by omega)]
  · intro t ht
    rw [clock,west_front _ _ (by omega), decide_eq_false (by omega)]

theorem period_floor (m p : Nat) (hm : 1 ≤ m) (hp : 0 < p)
    (per : ∀ t, clock (2*m+1) (t+p) = clock (2*m+1) t) : m < p := by
  apply Classical.byContradiction
  intro h
  have eq := per (m-p)
  rw [show m-p+p=m by omega, (first_contact m hm).1,
      (first_contact m hm).2 (m-p) (by omega)] at eq
  contradiction

/-- A mixture of odd-depth clocks 3,5,...,2n+1 over GF(2). -/
def mixture (a : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | n+1, t => xor (mixture a n t) (a n && clock (2*(n+1)+1) t)

/-- The first n positive parent times distinguish all 2^n mixtures.
This is the rank-n statement without a linear algebra library. -/
theorem distinguish (a b : Nat → Bool) (n : Nat)
    (eq : ∀ t, 1 ≤ t → t ≤ n → mixture a n t = mixture b n t) :
    ∀ i, i < n → a i = b i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have fc := first_contact (n+1) (by omega)
    have lower : ∀ i, i<n → a i = b i := by
      apply ih
      intro t ht h
      have e := eq t ht (by omega)
      simpa only [mixture, fc.2 t (by omega), Bool.and_false, Bool.xor_false] using e
    intro i hi
    by_cases ilt : i<n
    · exact lower i ilt
    rw [show i=n by omega]
    have same : ∀ k, k ≤ n → mixture a k (n+1) = mixture b k (n+1) := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k kh =>
        intro le
        rw [mixture, mixture, kh (by omega), lower k (by omega)]
    have e := eq (n+1) (by omega) (by omega)
    rw [mixture,mixture,fc.1, Bool.and_true, Bool.and_true, same n (by omega)] at e
    revert e
    cases mixture b n (n+1) <;> cases a n <;> cases b n <;> decide

end FlipComposition.Sources.Front
