module
public import Twins

/-!
# Autonomous black countdowns in Rule 30

A label is the number of consecutive black ticks from now until the first
white tick. Thus 0 denotes white and a black with A extra ticks has label
A+1. Lasts r t j n says exactly that n is the correct label at site j.

A survivor and a birth with a western black neighbour share the same
formula. Expressing that formula without subtraction preserves it under
clipping at any positive cap.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Clocks
open Rule30Jen Rule30Realization Rule30Census Rule30Twins

abbrev Labels := Int → Nat

/-- Six labels in order from four west through one east. -/
def clock (d c b a x e : Nat) : Nat :=
  if a = 0 then
    if x = 0 then
      if e = 0 then 0 else
        if b = 0 then (if c = 0 then 2 else d+3) else 1
    else b+1
  else if x = 0 ∧ e = 0 then b+1 else 0

def tick (f : Labels) (j : Int) : Nat :=
  clock (f (j-4)) (f (j-3)) (f (j-2)) (f (j-1)) (f j) (f (j+1))

def Correct (r : Row) (t : Nat) (f : Labels) : Prop := ∀ j, Lasts r t j (f j)

variable {r : Row} {t n : Nat} {j : Int}

theorem colour (h : Lasts r t j n) : evol r t j = decide (n ≠ 0) := by
  cases n with
  | zero => exact h.2
  | succ n => exact h.1 0 (by omega)

private theorem white (w : evol r t j = false) : Lasts r t j 0 :=
  ⟨fun _ hk => by omega,w⟩

private theorem blocked (a : evol r t (j-1) = true) (x : evol r t j = true) :
    Lasts r t j 1 := by
  refine ⟨fun k hk => ?_,?_⟩
  · rw [show k=0 by omega]
    exact x
  · rw [evol,a,x]
    rfl

private theorem add_two (b : Lasts r t (j-2) n)
    (a : evol r t (j-1) = false) (x : evol r t j = true) : Lasts r t j (n+2) := by
  have q := @extra_two r t n (j-2)
  rw [show j-2+1=j-1 by omega,show j-2+2=j by omega] at q
  exact q a x b

theorem decrement (h : Lasts r t j (n+1)) : Lasts r (t+1) j n := by
  constructor
  · intro k hk
    rw [show t+1+k=t+(k+1) by omega]
    exact h.1 _ (by omega)
  · rw [show t+1+n=t+(n+1) by omega]
    exact h.2

theorem unique (p : Lasts r t j n) {m : Nat} (q : Lasts r t j m) : n = m := by
  rcases Nat.lt_trichotomy n m with h|h|h
  · exact False.elim (Bool.false_ne_true (p.2.symm.trans (q.1 n h)))
  · exact h
  · exact False.elim (Bool.false_ne_true (q.2.symm.trans (p.1 m h)))

/-- Both an ordinary survivor and a birth from the west inherit the
current length two sites west plus one. -/
theorem inherit_west (b : Lasts r t (j-2) n)
    (old : evol r t (j-1) = true ∨ evol r t j = true)
    (x : evol r (t+1) j = true) : Lasts r (t+1) j (n+1) := by
  have a : evol r (t+1) (j-1) = !evol r t (j-2) := by
    rw [evol,show j-1-1=j-2 by omega,show j-1+1=j by omega]
    rcases old with w|w <;> rw [w] <;> cases evol r t (j-2) <;> cases evol r t (j-1) <;> rfl
  rw [colour b] at a
  cases n with
  | zero => exact blocked a x
  | succ n => exact add_two (decrement b) a x

/-- In an eastern birth, a gap of two whites blocks the new site after
one tick, three whites couple the two births and longer gaps give two ticks. -/
theorem east_birth {d c b : Nat} (hd : Lasts r t (j-4) d)
    (hc : Lasts r t (j-3) c) (hb : Lasts r t (j-2) b)
    (a : evol r t (j-1) = false) (x : evol r t j = false)
    (y : evol r (t+1) j = true) :
    Lasts r (t+1) j (if b = 0 then (if c = 0 then 2 else d+3) else 1) := by
  have u : evol r (t+1) (j-1) = evol r t (j-2) := by
    rw [evol,show j-1-1=j-2 by omega,show j-1+1=j by omega,a,x]
    cases evol r t (j-2) <;> rfl
  by_cases h : b = 0
  · rw [ite_eq_left h]
    have w : evol r t (j-2) = false := by simp [colour hb,h]
    rw [w] at u
    have v : evol r (t+1) (j-2) = evol r t (j-3) := by
      rw [evol,show j-2-1=j-3 by omega,show j-2+1=j-1 by omega,w,a]
      cases evol r t (j-3) <;> rfl
    by_cases k : c = 0
    · rw [ite_eq_left k]
      exact add_two (white (by simp [v,colour hc,k])) u y
    · rw [ite_eq_right k]
      have z : evol r t (j-3) = true := by simp [colour hc,k]
      have l := @inherit_west r t d (j-2)
      rw [show j-2-2=j-4 by omega,show j-2-1=j-3 by omega] at l
      exact add_two (l hd (Or.inl z) (v.trans z)) u y
  · rw [ite_eq_right h]
    exact blocked (by simp [u,colour hb,h]) y

/-- Local correctness only needs the six true countdowns. -/
theorem local_correct {d c b a x e : Nat} (hd : Lasts r t (j-4) d)
    (hc : Lasts r t (j-3) c) (hb : Lasts r t (j-2) b) (ha : Lasts r t (j-1) a)
    (hx : Lasts r t j x) (he : Lasts r t (j+1) e) :
    Lasts r (t+1) j (clock d c b a x e) := by
  have y : evol r (t+1) j = rule (decide (a ≠ 0)) (decide (x ≠ 0)) (decide (e ≠ 0)) := by
    rw [evol,colour ha,colour hx,colour he]
  unfold clock
  by_cases p : a = 0
  · rw [ite_eq_left p]
    by_cases q : x = 0
    · rw [ite_eq_left q]
      by_cases z : e = 0
      · rw [ite_eq_left z]
        exact white (by simpa [p,q,z,rule] using y)
      · rw [ite_eq_right z]
        exact east_birth hd hc hb (by simp [colour ha,p]) (by simp [colour hx,q])
          (by simpa [p,q,z,rule] using y)
    · rw [ite_eq_right q]
      exact inherit_west hb (Or.inr (by simp [colour hx,q])) (by simpa [p,q,rule] using y)
  · rw [ite_eq_right p]
    by_cases q : x = 0 ∧ e = 0
    · rw [ite_eq_left q]
      exact inherit_west hb (Or.inl (by simp [colour ha,p])) (by simpa [p,q.1,q.2,rule] using y)
    · rw [ite_eq_right q]
      apply white
      by_cases z : x = 0
      · have z' : e ≠ 0 := fun h => q ⟨z,h⟩
        simpa [p,z,z',rule] using y
      · simpa [p,z,rule] using y

theorem tick_correct {f : Labels} (h : Correct r t f) : Correct r (t+1) (tick f) :=
  fun _ => local_correct (h _) (h _) (h _) (h _) (h _) (h _)

/-- The subtraction-free clock agrees with simply decrementing a black site. -/
theorem black_decrements {f : Labels} (h : Correct r t f) (p : f j ≠ 0) :
    tick f j = f j - 1 := by
  have q := h j
  obtain ⟨n,w⟩ := Nat.exists_eq_succ_of_ne_zero p
  rw [w] at q ⊢
  exact unique (tick_correct h j) (decrement q)

/-- Scan west two sites at a time through the alternating suffix.
A finite fuel bound suffices whenever there is a white left exterior. -/
def scan (x : Row) (j : Int) : Nat → Nat
  | 0 => 0
  | k+1 => if x j then (if x (j-1) then 1 else scan x (j-2) k + 2) else 0

theorem scan_correct {b : Int} (outside : ∀ i, i ≤ b → evol r t i = false)
    (k : Nat) (bound : j ≤ b + 2 * (k : Int)) :
    Lasts r t j (scan (evol r t) j k) := by
  induction k generalizing j with
  | zero => exact white (outside j (by omega))
  | succ k ih =>
    cases x : evol r t j with
    | false => simpa [scan,x] using white x
    | true =>
      cases a : evol r t (j-1) with
      | true => simpa [scan,x,a] using blocked a x
      | false => simpa [scan,x,a] using add_two (ih (j := j-2) (by omega)) a x

def encode (x : Row) (b : Int) (j : Int) : Nat := scan x j (j-b).toNat

theorem encode_correct {b : Int} (outside : ∀ i, i ≤ b → evol r t i = false) :
    Correct r t (encode (evol r t) b) :=
  fun _ => scan_correct outside _ (by omega)

def run (f : Labels) : Nat → Labels
  | 0 => f
  | k+1 => tick (run f k)

theorem run_correct {f : Labels} (h : Correct r t f) (k : Nat) :
    Correct r (t+k) (run f k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact tick_correct ih

theorem start_correct {b : Int} (outside : ∀ i, i ≤ b → r i = false) (k : Nat) :
    Correct r k (run (encode r b) k) := by
  have h := run_correct (t := 0) (r := r) (encode_correct outside) k
  rw [Nat.zero_add] at h
  exact h

/-- Clipping only the inputs and the result suffices. -/
theorem clip_local (m d c b a x e : Nat) :
    min m (clock (min m d) (min m c) (min m b) (min m a) (min m x) (min m e)) =
    min m (clock d c b a x e) := by
  cases m with
  | zero => simp
  | succ m =>
    simp only [clock,Nat.min_eq_zero_iff,Nat.succ_ne_zero,false_or]
    repeat' first | omega | split

def clip (m : Nat) (f : Labels) : Labels := fun j => min m (f j)

def bounded (m : Nat) (f : Labels) : Nat → Labels
  | 0 => clip m f
  | k+1 => clip m (tick (bounded m f k))

theorem bounded_run (m : Nat) (f : Labels) (k : Nat) :
    bounded m f k = clip m (run f k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bounded,run,ih]
    exact funext (fun _ => clip_local m _ _ _ _ _ _)

/-- A bounded scan initializes the clipped labels locally. -/
theorem clip_scan {f : Labels} (h : Correct r t f) (k m : Nat) (bound : m ≤ 2*k) :
    min m (scan (evol r t) j k) = min m (f j) := by
  induction k generalizing j m with
  | zero => omega
  | succ k ih =>
    cases x : evol r t j with
    | false => simp [scan,x,unique (h j) (white x)]
    | true =>
      cases a : evol r t (j-1) with
      | true => simp [scan,x,a,unique (h j) (blocked a x)]
      | false =>
        simp only [scan,x,a,Bool.false_eq_true,ite_false,ite_true]
        have eq := unique (h j) (add_two (h (j-2)) a x)
        have near := ih (j := j-2) (m-2) (by omega)
        omega

theorem clipped_correct {f : Labels} (h : Correct r t f)
    (k m : Nat) (bound : m ≤ 2*k) (s : Nat) :
    bounded m (fun j => scan (evol r t) j k) s = clip m (run f s) := by
  induction s with
  | zero => exact funext (fun _ => clip_scan h k m bound)
  | succ s ih =>
    rw [bounded,run,ih]
    exact funext (fun _ => clip_local m _ _ _ _ _ _)

/-- The founder is black for two ticks, including tick zero. -/
def founder (i : Int) : Nat := if i = 0 then 2 else 0

theorem seed_correct (k : Nat) : Correct seed k (run founder k) := by
  have out (i : Int) (h : i ≤ -1) : seed i = false := by
    simp [seed,show i ≠ 0 by omega]
  have init : encode seed (-1) = founder := by
    funext i
    by_cases p : i = 0
    · subst i
      rfl
    · unfold encode
      cases (i - -1).toNat <;> simp [scan,founder,seed,p]
  rw [← init]
  exact start_correct out k

theorem seed_cell (k : Nat) (i : Int) :
    cell k i = decide (run founder k i ≠ 0) := by
  rw [← evol_seed]
  exact colour (seed_correct k i)

private def exampleRow (v : Bool) (i : Int) : Bool :=
  if i = 0 then v else decide (i = 1 ∨ i = 2 ∨ i = 6)

/-- True initial labels from 1110001 and 0110001 coincide from site 2
onwards, but the new lengths at site 5 differ by one. -/
theorem needs_west :
    ∃ r s : Row, ∃ f g : Labels, Correct r 0 f ∧ Correct s 0 g ∧
      (∀ i : Int, 2 ≤ i → f i = g i) ∧ tick f 5 = 4 ∧ tick g 5 = 5 := by
  have out (v : Bool) (i : Int) (h : i ≤ -1) : exampleRow v i = false := by
    simp [exampleRow,show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega,
      show i ≠ 6 by omega]
  refine ⟨exampleRow true,exampleRow false,encode (exampleRow true) (-1),
    encode (exampleRow false) (-1),start_correct (out true) 0,start_correct (out false) 0,
    ?_,rfl,rfl⟩
  intro i l
  by_cases h : i ≤ 6
  · have : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases this with p|p|p|p|p <;> subst i <;> rfl
  · unfold encode
    cases (i - -1).toNat <;> simp [scan,exampleRow,show i ≠ 0 by omega,
      show i ≠ 1 by omega,show i ≠ 2 by omega,show i ≠ 6 by omega]

/-- A black just east can create a birth even with identical labels to
the west and at the site itself. -/
theorem needs_east :
    ∃ r s : Row, ∃ f g : Labels, Correct r 0 f ∧ Correct s 0 g ∧
      (∀ i : Int, i ≤ -1 → f i = g i) ∧ tick f (-1) = 0 ∧ tick g (-1) = 2 := by
  refine ⟨fun _ => false,seed,fun _ => 0,founder,fun _ => white rfl,seed_correct 0,?_,rfl,rfl⟩
  intro i h
  simp [founder,show i ≠ 0 by omega]

end Ruliology.CellularAutomata.Rule30Clocks
