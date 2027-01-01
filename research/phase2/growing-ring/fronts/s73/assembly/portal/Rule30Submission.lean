import Ruliology.CellularAutomata.Rule30Jen
import Ruliology.CellularAutomata.Rule30Realization
import Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers

set_option autoImplicit false

namespace Rule30Submission

open Ruliology.CellularAutomata

/-! ### From the kit, newer than the verifier's commit (Trevor Cappallo with Claude): the declarations used from Rule30CheckerboardLock -/

namespace Rule30CheckerboardLock
open Rule30Jen Rule30Realization

/-- The checkerboard: black exactly at the odd positions. -/
def cb (i : Int) : Bool := decide (i % 2 = 1)

theorem cb_sub_one (i : Int) : cb (i - 1) = !cb i := by
  unfold cb
  have h : i % 2 = 0 ∨ i % 2 = 1 := by omega
  rcases h with h | h
  · have h' : (i - 1) % 2 = 1 := by omega
    simp [h, h']
  · have h' : (i - 1) % 2 = 0 := by omega
    simp [h, h']

theorem cb_add_one (i : Int) : cb (i + 1) = !cb i := by
  have := cb_sub_one (i + 1)
  rw [show i + 1 - 1 = i by omega] at this
  rw [this, Bool.not_not]

/-- The checkerboard at an even position plus `k`. -/
theorem cb_even_add (L : Int) (hL : L % 2 = 0) (k : Int) : cb (L + k) = cb k := by
  unfold cb
  have h : (L + k) % 2 = k % 2 := by omega
  rw [h]

/-- The checkerboard is a fixed point of rule 30. -/
theorem cb_fixed (i : Int) : rule (cb (i - 1)) (cb i) (cb (i + 1)) = cb i := by
  rw [cb_sub_one, cb_add_one]; cases cb i <;> rfl

/-- `y` is the image of `x` under rule 30 at every column `i ≤ B`. -/
def Pre (B : Int) (x y : Int → Bool) : Prop :=
  ∀ i, i ≤ B → y i = rule (x (i - 1)) (x i) (x (i + 1))

/-- `y` is the image of `x` on the whole line. -/
def PreAll (x y : Int → Bool) : Prop := ∀ i, y i = rule (x (i - 1)) (x i) (x (i + 1))

theorem PreAll.pre {x y : Int → Bool} (h : PreAll x y) (B : Int) : Pre B x y := fun i _ => h i

theorem preAll_evol (x : Int → Bool) (t : Nat) : PreAll (evol x t) (evol x (t + 1)) := fun _ => rfl

theorem rule_left {a b c n : Bool} (h : n = rule a b c) : a = xor n (b || c) := by
  subst h; cases a <;> cases b <;> cases c <;> rfl

/-- The backward scan. From the two cells `(x R, x (R + 1))` and the image cells `f n = y (R - n)`,
`back f n` is `(x (R - n), x (R - n + 1))`. -/
def back (f : Nat → Bool) : Nat → Bool × Bool → Bool × Bool
  | 0, s => s
  | n + 1, s => (xor (f n) ((back f n s).1 || (back f n s).2), (back f n s).1)

theorem back_spec (x y : Int → Bool) (R : Int) (N : Nat) (f : Nat → Bool) (h : Pre R x y)
    (hf : ∀ n : Nat, n < N → y (R - n) = f n) :
    ∀ n : Nat, n ≤ N → back f n (x R, x (R + 1)) = (x (R - n), x (R - n + 1))
  | 0, _ => by simp [back]
  | n + 1, hn => by
    have ih := back_spec x y R N f h hf n (by omega)
    have e1 : R - ((n + 1 : Nat) : Int) = R - (n : Int) - 1 := by omega
    have e2 : R - ((n + 1 : Nat) : Int) + 1 = R - (n : Int) := by omega
    have hr := rule_left (h (R - (n : Int)) (by omega))
    rw [hf n (by omega)] at hr
    show (xor (f n) ((back f n (x R, x (R + 1))).1 || (back f n (x R, x (R + 1))).2),
      (back f n (x R, x (R + 1))).1) = _
    rw [ih, e2, e1, hr]

/-- The image cells of a checkerboard stretch, read leftwards from a position of parity `p`
(`p = true` for odd). -/
def fcb (p : Bool) (n : Nat) : Bool := xor p (decide (n % 2 = 1))

theorem cb_sub_nat (R : Int) (n : Nat) : cb (R - n) = fcb (cb R) n := by
  unfold fcb cb
  have h : R % 2 = 0 ∨ R % 2 = 1 := by omega
  have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h with h | h <;> rcases hn with hn | hn
  · have : (R - (n : Int)) % 2 = 0 := by omega
    simp [h, hn, this]
  · have : (R - (n : Int)) % 2 = 1 := by omega
    simp [h, hn, this]
  · have : (R - (n : Int)) % 2 = 1 := by omega
    simp [h, hn, this]
  · have : (R - (n : Int)) % 2 = 0 := by omega
    simp [h, hn, this]

/-- Over a checkerboard stretch the scan forgets its start within four steps, at both parities:
after four and five steps it reads the checkerboard. -/
theorem back_clean : ∀ p s0 s1 : Bool,
    (back (fcb p) 4 (s0, s1)).1 = fcb p 4 ∧ (back (fcb p) 5 (s0, s1)).1 = fcb p 5 ∧
    (back (fcb p) 6 (s0, s1)).1 = fcb p 6 := by decide

/-- Two adjacent checkerboard cells of a predecessor, with a checkerboard image to their left,
continue as the checkerboard for ever. -/
theorem clean_run (x y : Int → Bool) (c : Int) (h : Pre c x y) (hy : ∀ i, i ≤ c → y i = cb i)
    (h0 : x c = cb c) (h1 : x (c + 1) = cb (c + 1)) :
    ∀ n : Nat, x (c - n) = cb (c - n) ∧ x (c - n + 1) = cb (c - n + 1)
  | 0 => by simpa using ⟨h0, h1⟩
  | n + 1 => by
    obtain ⟨a, b⟩ := clean_run x y c h hy h0 h1 n
    have e1 : c - ((n + 1 : Nat) : Int) = c - (n : Int) - 1 := by omega
    have e2 : c - ((n + 1 : Nat) : Int) + 1 = c - (n : Int) := by omega
    have hr := rule_left (h (c - (n : Int)) (by omega))
    rw [hy _ (by omega), a, b, cb_add_one] at hr
    rw [e2, e1]
    refine ⟨?_, a⟩
    rw [hr, cb_sub_one]; cases cb (c - (n : Int)) <;> rfl

theorem clean_left (x y : Int → Bool) (c : Int) (h : Pre c x y) (hy : ∀ i, i ≤ c → y i = cb i)
    (h0 : x c = cb c) (h1 : x (c + 1) = cb (c + 1)) : ∀ i, i ≤ c → x i = cb i := by
  intro i hi
  have := (clean_run x y c h hy h0 h1 (c - i).toNat).1
  rwa [show c - ((c - i).toNat : Int) = i by omega] at this

/-- A predecessor of a checkerboard stretch `[j + 1, j + 4]` is the checkerboard at `j`. -/
theorem pre_clean_cell (x y : Int → Bool) (j : Int) (h : Pre (j + 4) x y)
    (hy : ∀ i, j < i → i ≤ j + 4 → y i = cb i) : x j = cb j := by
  have hs := back_spec x y (j + 4) 4 (fcb (cb (j + 4))) h
    (fun n hn => by rw [hy _ (by omega) (by omega), cb_sub_nat]) 4 (Nat.le_refl 4)
  have ht := (back_clean (cb (j + 4)) (x (j + 4)) (x (j + 4 + 1))).1
  rw [hs] at ht
  have e : j + 4 - ((4 : Nat) : Int) = j := by omega
  rw [e] at ht
  have ht' : x j = fcb (cb (j + 4)) 4 := ht
  rw [ht', ← cb_sub_nat, e]

/-- **Four cells per step, at most.** If the image is the checkerboard left of `L`, every
predecessor is the checkerboard left of `L - 4`. -/
theorem pre_clean_left (x y : Int → Bool) (L : Int) (h : Pre (L - 1) x y)
    (hy : ∀ i, i < L → y i = cb i) : ∀ i, i < L - 4 → x i = cb i := by
  intro i hi
  exact pre_clean_cell x y i (fun k hk => h k (by omega)) (fun k _ hk => hy k (by omega))

/-- If the image is the checkerboard right of `R`, every predecessor is the checkerboard from
`R` on. -/
theorem pre_clean_right (x y : Int → Bool) (R : Int) (h : PreAll x y)
    (hy : ∀ i, R < i → y i = cb i) : ∀ i, R ≤ i → x i = cb i := by
  intro i hi
  exact pre_clean_cell x y i (h.pre _) (fun k hk _ => hy k (by omega))

/-- Two predecessors of one image that agree at two adjacent cells agree to their left. -/
theorem pre_agree_left (x x' y : Int → Bool) (c : Int) (h : Pre c x y) (h' : Pre c x' y)
    (h0 : x c = x' c) (h1 : x (c + 1) = x' (c + 1)) :
    ∀ n : Nat, x (c - n) = x' (c - n) ∧ x (c - n + 1) = x' (c - n + 1)
  | 0 => by simpa using ⟨h0, h1⟩
  | n + 1 => by
    obtain ⟨a, b⟩ := pre_agree_left x x' y c h h' h0 h1 n
    have e1 : c - ((n + 1 : Nat) : Int) = c - (n : Int) - 1 := by omega
    have e2 : c - ((n + 1 : Nat) : Int) + 1 = c - (n : Int) := by omega
    have hr := rule_left (h (c - (n : Int)) (by omega))
    have hr' := rule_left (h' (c - (n : Int)) (by omega))
    rw [e2, e1]
    exact ⟨by rw [hr, hr', a, b], a⟩

/-- **Unique pasts.** An image that is the checkerboard right of `R` has at most one predecessor
among all configurations of the line. -/
theorem pre_unique (x x' y : Int → Bool) (R : Int) (h : PreAll x y) (h' : PreAll x' y)
    (hy : ∀ i, R < i → y i = cb i) : x = x' := by
  have hx := pre_clean_right x y R h hy
  have hx' := pre_clean_right x' y R h' hy
  funext i
  by_cases hi : R ≤ i
  · rw [hx i hi, hx' i hi]
  · have := (pre_agree_left x x' y R (h.pre R) (h'.pre R) (by rw [hx R (by omega), hx' R (by omega)])
      (by rw [hx _ (by omega), hx' _ (by omega)]) (R - i).toNat).1
    rwa [show R - ((R - i).toNat : Int) = i by omega] at this

/-- The predecessor of `y` that is the checkerboard from `R` on: scan leftwards from `R`. -/
def pred (y : Int → Bool) (R : Int) (i : Int) : Bool :=
  if R ≤ i then cb i else (back (fun n => y (R - n)) (R - i).toNat (cb R, cb (R + 1))).1

theorem pred_right (y : Int → Bool) (R i : Int) (hi : R ≤ i) : pred y R i = cb i := by
  simp [pred, hi]

theorem pred_scan (y : Int → Bool) (R : Int) :
    ∀ n : Nat, back (fun n => y (R - n)) n (cb R, cb (R + 1)) = (pred y R (R - n), pred y R (R - n + 1))
  | 0 => by
    show (cb R, cb (R + 1)) = _
    rw [show R - ((0 : Nat) : Int) = R by omega, pred_right y R R (by omega),
      pred_right y R (R + 1) (by omega)]
  | n + 1 => by
    have ih := pred_scan y R n
    have e2 : R - ((n + 1 : Nat) : Int) + 1 = R - (n : Int) := by omega
    show (xor (y (R - n)) ((back _ n (cb R, cb (R + 1))).1 || (back _ n (cb R, cb (R + 1))).2),
      (back _ n (cb R, cb (R + 1))).1) = _
    rw [e2, ih]
    have : pred y R (R - ((n + 1 : Nat) : Int)) =
        xor (y (R - n)) (pred y R (R - n) || pred y R (R - n + 1)) := by
      have hlt : ¬ R ≤ R - ((n + 1 : Nat) : Int) := by omega
      have ht : (R - (R - ((n + 1 : Nat) : Int))).toNat = n + 1 := by omega
      conv => lhs; unfold pred
      simp only [hlt, ↓reduceIte, ht]
      show xor (y (R - n)) ((back _ n (cb R, cb (R + 1))).1 || (back _ n (cb R, cb (R + 1))).2) = _
      rw [ih]
    rw [this]

/-- `pred y R` is a predecessor of `y` on the whole line, if `y` is the checkerboard right of
`R`. -/
theorem pred_pre (y : Int → Bool) (R : Int) (hy : ∀ i, R < i → y i = cb i) :
    PreAll (pred y R) y := by
  intro i
  by_cases hi : R < i
  · rw [hy i hi, pred_right y R _ (by omega), pred_right y R _ (by omega),
      pred_right y R _ (by omega), cb_fixed]
  · have h := pred_scan y R ((R - i).toNat + 1)
    have e0 : R - (((R - i).toNat : Nat) : Int) = i := by omega
    have e1 : R - (((R - i).toNat + 1 : Nat) : Int) = i - 1 := by omega
    have e2 : R - (((R - i).toNat + 1 : Nat) : Int) + 1 = i := by omega
    have h0 := pred_scan y R (R - i).toNat
    rw [e0] at h0
    have hstep : back (fun n => y (R - n)) ((R - i).toNat + 1) (cb R, cb (R + 1)) =
        (xor (y i) (pred y R i || pred y R (i + 1)), pred y R i) := by
      show (xor (y (R - ((R - i).toNat : Int)))
        ((back _ (R - i).toNat (cb R, cb (R + 1))).1 || (back _ (R - i).toNat (cb R, cb (R + 1))).2),
        (back _ (R - i).toNat (cb R, cb (R + 1))).1) = _
      rw [h0, e0]
    rw [hstep, e2, e1] at h
    have hl : pred y R (i - 1) = xor (y i) (pred y R i || pred y R (i + 1)) :=
      (congrArg Prod.fst h).symm
    rw [hl]
    cases y i <;> cases pred y R i <;> cases pred y R (i + 1) <;> rfl

/-- A finite perturbation of the checkerboard. -/
def FinPert (x : Int → Bool) : Prop := ∃ A B : Int, ∀ i, i < A ∨ B < i → x i = cb i

/-- The letters `1101101 a a 1`. -/
def letter (a : Bool) (k : Nat) : Bool :=
  [true, true, false, true, true, false, true, a, a, true].getD k false

/-- The lock with free letter `a`: `L` is even, the row is the checkerboard left of `L`, and its
differences from the checkerboard at `L, …, L + 9` read `1101101 a a 1`. -/
def LockAt (a : Bool) (y : Int → Bool) (L : Int) : Prop :=
  L % 2 = 0 ∧ (∀ i, i < L → y i = cb i) ∧
    ∀ k : Nat, k < 10 → y (L + k) = xor (cb (L + k)) (letter a k)

/-- The lock: `LockAt a` for some `a`. -/
def Lock (y : Int → Bool) (L : Int) : Prop := ∃ a, LockAt a y L

/-- The image cells of a locked row, read leftwards from `L + 9`. -/
def flock (a : Bool) (n : Nat) : Bool :=
  if n < 10 then xor (decide ((9 - n) % 2 = 1)) (letter a (9 - n)) else decide ((n + 1) % 2 = 1)

/-- The free letter of the predecessor: `a = 1` is followed by `0`, and `a = 0` by `1` unless the
two cells at `L + 9, L + 10` of the predecessor differ from the checkerboard as `(1, 0)`. -/
def nextLetter (a s0 s1 : Bool) : Bool := !a && !(!s0 && !s1)

/-- **The eight cases.** With the image locked at `L`, scan from the cells `(s0, s1)` of a
predecessor at `L + 9, L + 10`. Its cells `L - 4, …, L + 5` read the lock again, and its cells
`L - 5`, `L - 6` are the checkerboard. -/
theorem lock_table : ∀ a s0 s1 : Bool,
    (∀ j : Nat, j < 10 → (back (flock a) (13 - j) (s0, s1)).1 =
      xor (decide (j % 2 = 1)) (letter (nextLetter a s0 s1) j)) ∧
    (back (flock a) 14 (s0, s1)).1 = true ∧ (back (flock a) 15 (s0, s1)).1 = false := by decide

theorem cb_nat (k : Nat) : cb (k : Int) = decide (k % 2 = 1) := by
  unfold cb
  have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hk with hk | hk
  · have : ((k : Int)) % 2 = 0 := by omega
    simp [hk, this]
  · have : ((k : Int)) % 2 = 1 := by omega
    simp [hk, this]

theorem lockAt_flock {a : Bool} {y : Int → Bool} {L : Int} (h : LockAt a y L) :
    ∀ n : Nat, n < 16 → y (L + 9 - n) = flock a n := by
  obtain ⟨hL, hclean, hword⟩ := h
  intro n hn
  unfold flock
  by_cases h10 : n < 10
  · simp only [h10, ↓reduceIte]
    have := hword (9 - n) (by omega)
    rw [show L + ((9 - n : Nat) : Int) = L + 9 - n by omega] at this
    rw [this, show L + 9 - (n : Int) = L + ((9 - n : Nat) : Int) by omega, cb_even_add L hL, cb_nat]
  · simp only [h10, ↓reduceIte]
    rw [hclean _ (by omega)]
    unfold cb
    have hn2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hn2 with hn2 | hn2
    · have h1 : (L + 9 - (n : Int)) % 2 = 1 := by omega
      have h2 : (n + 1) % 2 = 1 := by omega
      simp [h1, h2]
    · have h1 : (L + 9 - (n : Int)) % 2 = 0 := by omega
      have h2 : (n + 1) % 2 = 0 := by omega
      simp [h1, h2]

/-- **The lock is kept by every predecessor**, with its free letter given by `nextLetter`. Only
the columns `i ≤ L + 9` are used. -/
theorem lockAt_pre (a : Bool) (x y : Int → Bool) (L : Int) (h : Pre (L + 9) x y)
    (hy : LockAt a y L) :
    LockAt (nextLetter a (x (L + 9)) (x (L + 10))) x (L - 4) := by
  have hL := hy.1
  have hs := back_spec x y (L + 9) 16 (flock a) h (lockAt_flock hy)
  obtain ⟨hw, h14, h15⟩ := lock_table a (x (L + 9)) (x (L + 10))
  have c5 : x (L - 5) = cb (L - 5) := by
    have := hs 14 (by omega)
    rw [show L + 9 + 1 = L + 10 by omega] at this
    rw [this] at h14
    rw [show L + 9 - ((14 : Nat) : Int) = L - 5 by omega] at h14
    have h14' : x (L - 5) = true := h14
    rw [h14']; unfold cb
    have : (L - 5) % 2 = 1 := by omega
    simp [this]
  have c6 : x (L - 6) = cb (L - 6) := by
    have := hs 15 (by omega)
    rw [show L + 9 + 1 = L + 10 by omega] at this
    rw [this] at h15
    rw [show L + 9 - ((15 : Nat) : Int) = L - 6 by omega] at h15
    have h15' : x (L - 6) = false := h15
    rw [h15']; unfold cb
    have : (L - 6) % 2 = 0 := by omega
    simp [this]
  refine ⟨by omega, ?_, ?_⟩
  · intro i hi
    by_cases h5 : i = L - 5
    · rw [h5]; exact c5
    · exact clean_left x y (L - 6) (fun k hk => h k (by omega)) (fun k hk => hy.2.1 k (by omega))
        c6 (by rw [show L - 6 + 1 = L - 5 by omega]; exact c5) i (by omega)
  · intro j hj
    have := hs (13 - j) (by omega)
    rw [show L + 9 + 1 = L + 10 by omega] at this
    have hwj := hw j hj
    rw [this] at hwj
    rw [show L + 9 - ((13 - j : Nat) : Int) = L - 4 + j by omega] at hwj
    have hwj' : x (L - 4 + j) = xor (decide (j % 2 = 1))
        (letter (nextLetter a (x (L + 9)) (x (L + 10))) j) := hwj
    rw [hwj', cb_even_add (L - 4) (by omega), cb_nat]

/-- **If the image is locked at `L`, every predecessor is locked at `L - 4`.** -/
theorem lock_pre (x y : Int → Bool) (L : Int) (h : Pre (L + 9) x y) (hy : Lock y L) :
    Lock x (L - 4) := by
  obtain ⟨a, ha⟩ := hy
  exact ⟨_, lockAt_pre a x y L h ha⟩

/-- A locked row differs from the checkerboard at `L`, and nowhere to its left. -/
theorem lock_front {y : Int → Bool} {L : Int} (h : Lock y L) :
    (∀ i, i < L → y i = cb i) ∧ y L = !cb L := by
  obtain ⟨a, _, hclean, hword⟩ := h
  refine ⟨hclean, ?_⟩
  have := hword 0 (by omega)
  simp only [Int.natCast_zero, Int.add_zero] at this
  rw [this]; cases cb L <;> rfl

/-- **The locked front moves exactly four cells per step.** If `evol x t` is locked at `L`, then
`x` is locked at `L - 4 t`. -/
theorem lock_run (x : Int → Bool) : ∀ (t : Nat) (L : Int), Lock (evol x t) L → Lock x (L - 4 * t)
  | 0, L, h => by
    rw [show L - 4 * ((0 : Nat) : Int) = L by omega]; exact h
  | t + 1, L, h => by
    have h1 := lock_pre (evol x t) (evol x (t + 1)) L ((preAll_evol x t).pre _) h
    have := lock_run x t (L - 4) h1
    rwa [show L - 4 - 4 * (t : Int) = L - 4 * ((t + 1 : Nat) : Int) by omega] at this

/-- If `evol x t` is locked at `L`, the left front of `x` is at `L - 4 t` exactly. -/
theorem front_exact (x : Int → Bool) (t : Nat) (L : Int) (h : Lock (evol x t) L) :
    (∀ i, i < L - 4 * t → x i = cb i) ∧ x (L - 4 * t) = !cb (L - 4 * t) :=
  lock_front (lock_run x t L h)

end Rule30CheckerboardLock

/-! ### From the kit, newer than the verifier's commit (Trevor Cappallo with Claude): the declarations used from Rule30TwoColumnNotRegular -/

namespace Rule30TwoColumnNotRegular
open Rule30Jen (rule)
open Rule30Realization (evol column_realizable_unique)
open Rule30CheckerboardLock

/-- Right of the perturbation the checkerboard survives, losing one cell per step. -/
theorem evol_clean_right (x : Int → Bool) (B : Int) (h : ∀ i, B < i → x i = cb i) :
    ∀ (t : Nat) (i : Int), B + t < i → evol x t i = cb i
  | 0, i, hi => h i (by omega)
  | t + 1, i, hi => by
    show rule (evol x t (i - 1)) (evol x t i) (evol x t (i + 1)) = cb i
    rw [evol_clean_right x B h t (i - 1) (by omega), evol_clean_right x B h t i (by omega),
      evol_clean_right x B h t (i + 1) (by omega), cb_fixed]

end Rule30TwoColumnNotRegular

/-! ### From the kit, newer than the verifier's commit (Krzysztof Woś with Gemini): the declarations used from Rule30CheckerboardPerturbationCones -/

namespace Rule30CheckerboardPerturbationCones
open Rule30Jen Rule30Realization Rule30CheckerboardLock

/-- A `t`-step chain of rule-30 predecessors valid on columns `i ≤ B`. -/
def PreChain (B : Int) (t : Nat) (xs : Nat → Int → Bool) : Prop :=
  ∀ s, s < t → Pre B (xs s) (xs (s + 1))

theorem preChain_evol (x : Int → Bool) (B : Int) (t : Nat) : PreChain B t (evol x) :=
  fun s _ => (preAll_evol x s).pre B

/-- Two predecessors of images that agree on `i ≤ c`, agreeing at `c` and `c + 1`, agree on all
`i ≤ c + 1`. -/
theorem pre_agree_left_of_eq (x x' y y' : Int → Bool) (c : Int)
    (h : Pre c x y) (h' : Pre c x' y') (hy : ∀ i, i ≤ c → y i = y' i)
    (h0 : x c = x' c) (h1 : x (c + 1) = x' (c + 1)) :
    ∀ i, i ≤ c + 1 → x i = x' i := by
  have h'y : Pre c x' y := fun i hi => by rw [hy i hi]; exact h' i hi
  intro i hi
  by_cases hc : i = c + 1
  · rw [hc]; exact h1
  · have := (pre_agree_left x x' y c h h'y h0 h1 (c - i).toNat).1
    rwa [show c - ((c - i).toNat : Int) = i by omega] at this

/-- Shrinking clean cone: along a `t`-step `PreChain B t xs`, a checkerboard stretch of length
`3 * t + 2` on `(c, c + 3 * t + 2]` (`c + 3 * t + 2 ≤ B`) stays checkerboard on
`[c + 1 - s, c + 3 * t + 2 - 4 * s]` after `s` backward steps (`s ≤ t`). -/
theorem preChain_clean_cone (B : Int) (t : Nat) (xs : Nat → Int → Bool) (c : Int)
    (hchain : PreChain B t xs) (hB : c + 3 * (t : Int) + 2 ≤ B)
    (hgap : ∀ i, c < i → i ≤ c + 3 * (t : Int) + 2 → xs t i = cb i) :
    ∀ s : Nat, s ≤ t → ∀ j : Int,
      c + 1 - (s : Int) ≤ j → j ≤ c + 3 * (t : Int) + 2 - 4 * (s : Int) →
      xs (t - s) j = cb j
  | 0, _, j, hj1, hj2 => by
    simp only [Nat.sub_zero, Int.natCast_zero, Int.sub_zero, Int.mul_zero] at hj1 hj2 ⊢
    exact hgap j (by omega) (by omega)
  | s + 1, hs, j, hj1, hj2 => by
    have ih := preChain_clean_cone B t xs c hchain hB hgap s (by omega)
    have hstep : Pre B (xs (t - (s + 1))) (xs (t - s)) := by
      have hpre := hchain (t - (s + 1)) (by omega)
      rwa [show t - (s + 1) + 1 = t - s by omega] at hpre
    exact pre_clean_cell (xs (t - (s + 1))) (xs (t - s)) j
      (fun k hk => hstep k (by omega))
      (fun k hk1 hk2 => ih k (by omega) (by omega))

private theorem preChain_screened_agree_step (B : Int) (t : Nat) (xs xs' : Nat → Int → Bool)
    (c : Int) (hchain : PreChain B t xs) (hchain' : PreChain B t xs')
    (hB : c + 3 * (t : Int) + 2 ≤ B)
    (hleft : ∀ i, i ≤ c → xs t i = xs' t i)
    (hgap : ∀ i, c < i → i ≤ c + 3 * (t : Int) + 2 → xs t i = cb i)
    (hgap' : ∀ i, c < i → i ≤ c + 3 * (t : Int) + 2 → xs' t i = cb i) :
    ∀ s : Nat, s ≤ t → ∀ i : Int, i ≤ c + 2 - (s : Int) → xs (t - s) i = xs' (t - s) i
  | 0, _, i, hi => by
    simp only [Nat.sub_zero, Int.natCast_zero, Int.sub_zero] at hi ⊢
    by_cases hle : i ≤ c
    · exact hleft i hle
    · rw [hgap i (by omega) (by omega), hgap' i (by omega) (by omega)]
  | s + 1, hs, i, hi => by
    have ih := preChain_screened_agree_step B t xs xs' c hchain hchain' hB hleft hgap hgap' s (by omega)
    have hc1 := preChain_clean_cone B t xs c hchain hB hgap (s + 1) hs
    have hc2 := preChain_clean_cone B t xs' c hchain' hB hgap' (s + 1) hs
    have hstep : Pre B (xs (t - (s + 1))) (xs (t - s)) := by
      have hpre := hchain (t - (s + 1)) (by omega)
      rwa [show t - (s + 1) + 1 = t - s by omega] at hpre
    have hstep' : Pre B (xs' (t - (s + 1))) (xs' (t - s)) := by
      have hpre := hchain' (t - (s + 1)) (by omega)
      rwa [show t - (s + 1) + 1 = t - s by omega] at hpre
    let c' : Int := c + 1 - ((s + 1 : Nat) : Int)
    have h0 : xs (t - (s + 1)) c' = xs' (t - (s + 1)) c' := by
      rw [hc1 c' (by omega) (by omega), hc2 c' (by omega) (by omega)]
    have h1 : xs (t - (s + 1)) (c' + 1) = xs' (t - (s + 1)) (c' + 1) := by
      rw [hc1 (c' + 1) (by omega) (by omega), hc2 (c' + 1) (by omega) (by omega)]
    exact pre_agree_left_of_eq (xs (t - (s + 1))) (xs' (t - (s + 1))) (xs (t - s)) (xs' (t - s))
      c' (fun k hk => hstep k (by omega)) (fun k hk => hstep' k (by omega))
      (fun k hk => ih k (by omega)) h0 h1 i (by omega)

/-- Universal backward causal screening theorem: if two `t`-step `PreChain B` chains agree for all
`i ≤ c` at time `t` and both equal `cb` on the `3 * t + 2` cells `(c, c + 3 * t + 2]`
(`c + 3 * t + 2 ≤ B`), then they agree on all `i ≤ c + 2 - t` at time `0`, regardless of their
values for `i > c + 3 * t + 2`. -/
theorem preChain_screened_agree (B : Int) (t : Nat) (xs xs' : Nat → Int → Bool) (c : Int)
    (hchain : PreChain B t xs) (hchain' : PreChain B t xs')
    (hB : c + 3 * (t : Int) + 2 ≤ B)
    (hleft : ∀ i, i ≤ c → xs t i = xs' t i)
    (hgap : ∀ i, c < i → i ≤ c + 3 * (t : Int) + 2 → xs t i = cb i)
    (hgap' : ∀ i, c < i → i ≤ c + 3 * (t : Int) + 2 → xs' t i = cb i) :
    ∀ i : Int, i ≤ c + 2 - (t : Int) → xs 0 i = xs' 0 i := by
  have h := preChain_screened_agree_step B t xs xs' c hchain hchain' hB hleft hgap hgap' t (Nat.le_refl t)
  simpa only [Nat.sub_self] using h

/-- `LockAt a y L` depends only on `y` at columns `i ≤ L + 9`. -/
theorem lockAt_of_agree_left {a : Bool} {y y' : Int → Bool} {L : Int}
    (h : LockAt a y' L) (heq : ∀ i, i ≤ L + 9 → y i = y' i) : LockAt a y L := by
  obtain ⟨h2, hclean, hword⟩ := h
  refine ⟨h2, fun i hi => ?_, fun k hk => ?_⟩
  · rw [heq i (by omega)]; exact hclean i hi
  · rw [heq (L + k) (by omega)]; exact hword k hk

/-- Transfer of `LockAt` across a `3 * t + 2` checkerboard buffer whenever `L + t + 7 ≤ c`. -/
theorem lockAt_transfer_of_cb_gap (B : Int) (t : Nat) (xs xs' : Nat → Int → Bool) (c L : Int)
    (a : Bool) (hchain : PreChain B t xs) (hchain' : PreChain B t xs')
    (hB : c + 3 * (t : Int) + 2 ≤ B) (hLc : L + (t : Int) + 7 ≤ c)
    (hleft : ∀ i, i ≤ c → xs t i = xs' t i)
    (hgap : ∀ i, c < i → i ≤ c + 3 * (t : Int) + 2 → xs t i = cb i)
    (hgap' : ∀ i, c < i → i ≤ c + 3 * (t : Int) + 2 → xs' t i = cb i)
    (hlock : LockAt a (xs' 0) L) : LockAt a (xs 0) L := by
  have hag := preChain_screened_agree B t xs xs' c hchain hchain' hB hleft hgap hgap'
  exact lockAt_of_agree_left hlock (fun i hi => hag i (by omega))

/-- Transfer of `Lock` across a `3 * t + 2` checkerboard buffer whenever `L + t + 7 ≤ c`. -/
theorem lock_transfer_of_cb_gap (B : Int) (t : Nat) (xs xs' : Nat → Int → Bool) (c L : Int)
    (hchain : PreChain B t xs) (hchain' : PreChain B t xs')
    (hB : c + 3 * (t : Int) + 2 ≤ B) (hLc : L + (t : Int) + 7 ≤ c)
    (hleft : ∀ i, i ≤ c → xs t i = xs' t i)
    (hgap : ∀ i, c < i → i ≤ c + 3 * (t : Int) + 2 → xs t i = cb i)
    (hgap' : ∀ i, c < i → i ≤ c + 3 * (t : Int) + 2 → xs' t i = cb i)
    (hlock : Lock (xs' 0) L) : Lock (xs 0) L := by
  obtain ⟨a, ha⟩ := hlock
  exact ⟨a, lockAt_transfer_of_cb_gap B t xs xs' c L a hchain hchain' hB hLc hleft hgap hgap' ha⟩

/-- Whole-line lock transfer across a `3 * t + 2` checkerboard buffer: `x` may have an arbitrary
infinite right tail beyond `c + 3 * t + 2` at time `t`. -/
theorem evol_lock_of_screened_cluster (t : Nat) (x x' : Int → Bool) (c L : Int)
    (hLc : L + (t : Int) + 7 ≤ c)
    (hleft : ∀ i, i ≤ c → evol x t i = evol x' t i)
    (hgap : ∀ i, c < i → i ≤ c + 3 * (t : Int) + 2 → evol x t i = cb i)
    (hgap' : ∀ i, c < i → i ≤ c + 3 * (t : Int) + 2 → evol x' t i = cb i)
    (hlock : Lock x' L) : Lock x L :=
  lock_transfer_of_cb_gap (c + 3 * (t : Int) + 2) t (evol x) (evol x') c L
    (preChain_evol x _ t) (preChain_evol x' _ t) (Int.le_refl _) hLc hleft hgap hgap' hlock

/-- Spatial shift of a whole-line configuration by `d`. -/
def shiftCfg (d : Int) (y : Int → Bool) (i : Int) : Bool := y (i + d)

private theorem cb_add_even {d : Int} (hd : d % 2 = 0) (i : Int) : cb (i + d) = cb i := by
  rw [Int.add_comm]
  exact cb_even_add d hd i

theorem evol_shift (d : Int) (x : Int → Bool) :
    ∀ (t : Nat) (i : Int), evol (shiftCfg d x) t i = evol x t (i + d)
  | 0, _ => rfl
  | t + 1, i => by
    show rule (evol (shiftCfg d x) t (i - 1)) (evol (shiftCfg d x) t i)
        (evol (shiftCfg d x) t (i + 1)) =
      rule (evol x t (i + d - 1)) (evol x t (i + d)) (evol x t (i + d + 1))
    rw [evol_shift d x t, evol_shift d x t, evol_shift d x t,
      show i - 1 + d = i + d - 1 by omega, show i + 1 + d = i + d + 1 by omega]

theorem lockAt_shift {a : Bool} {y : Int → Bool} {L d : Int} (hd : d % 2 = 0)
    (h : LockAt a y L) : LockAt a (shiftCfg d y) (L - d) := by
  obtain ⟨hL, hclean, hword⟩ := h
  refine ⟨by omega, fun i hi => ?_, fun k hk => ?_⟩
  · unfold shiftCfg
    rw [hclean (i + d) (by omega), cb_add_even hd]
  · unfold shiftCfg
    rw [show L - d + (k : Int) + d = L + (k : Int) by omega, hword k hk,
      show L + (k : Int) = L - d + (k : Int) + d by omega, cb_add_even hd]

theorem lock_shift {y : Int → Bool} {L d : Int} (hd : d % 2 = 0)
    (h : Lock y L) : Lock (shiftCfg d y) (L - d) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, lockAt_shift hd ha⟩

/-- Uniqueness of `t`-step preimages of a configuration that is `cb` right of `R`. -/
theorem evol_unique_of_cb_right :
    ∀ (t : Nat) (x x' : Int → Bool) (R : Int),
      evol x t = evol x' t → (∀ i, R < i → evol x t i = cb i) → x = x'
  | 0, _, _, _, h, _ => h
  | t + 1, x, x', R, h, hcb => by
    have hpre : evol x t = evol x' t :=
      pre_unique (evol x t) (evol x' t) (evol x (t + 1)) R
        (preAll_evol x t) (by rw [h]; exact preAll_evol x' t) hcb
    have hcb' : ∀ i, R - 1 < i → evol x t i = cb i := fun i hi =>
      pre_clean_right (evol x t) (evol x (t + 1)) R (preAll_evol x t) hcb i (by omega)
    exact evol_unique_of_cb_right t x x' (R - 1) hpre hcb'

/-- `t`-fold iterated backward `pred` starting from right endpoint `R`. -/
def iterPred (y : Int → Bool) (R : Int) : Nat → Int → Bool
  | 0 => y
  | t + 1 => pred (iterPred y R t) (R - (t : Int))

theorem iterPred_right (y : Int → Bool) (R : Int) (hy : ∀ i, R < i → y i = cb i) :
    ∀ (t : Nat) (i : Int), R - (t : Int) < i → iterPred y R t i = cb i
  | 0, i, hi => hy i (by omega)
  | t + 1, i, hi => pred_right (iterPred y R t) (R - (t : Int)) i (by omega)

theorem iterPred_preAll (y : Int → Bool) (R : Int) (hy : ∀ i, R < i → y i = cb i) (t : Nat) :
    PreAll (iterPred y R (t + 1)) (iterPred y R t) :=
  pred_pre (iterPred y R t) (R - (t : Int)) (iterPred_right y R hy t)

theorem evol_iterPred (y : Int → Bool) (R : Int) (hy : ∀ i, R < i → y i = cb i) :
    ∀ t : Nat, evol (iterPred y R t) t = y
  | 0 => rfl
  | t + 1 => by
    have hstep : evol (iterPred y R (t + 1)) 1 = iterPred y R t := by
      funext i
      exact (iterPred_preAll y R hy t i).symm
    have hshift : ∀ (u : Nat) (z : Int → Bool), evol z (u + 1) = evol (evol z 1) u := by
      intro u z
      induction u with
      | zero => rfl
      | succ u ih =>
        funext i
        show rule (evol z (u + 1) (i - 1)) (evol z (u + 1) i) (evol z (u + 1) (i + 1)) =
          rule (evol (evol z 1) u (i - 1)) (evol (evol z 1) u i) (evol (evol z 1) u (i + 1))
        rw [ih]
    rw [hshift t (iterPred y R (t + 1)), hstep]
    exact evol_iterPred y R hy t

theorem evol_add (x : Int → Bool) (u : Nat) :
    ∀ t : Nat, evol x (u + t) = evol (evol x u) t
  | 0 => rfl
  | t + 1 => by
    funext i
    show rule (evol x (u + t) (i - 1)) (evol x (u + t) i) (evol x (u + t) (i + 1)) =
      rule (evol (evol x u) t (i - 1)) (evol (evol x u) t i) (evol (evol x u) t (i + 1))
    rw [evol_add x u t]

/-- All-ones bitmask of width `M`: bits `0, ..., M - 1` are `true`. -/
def allOnes (M : Nat) : Nat := (1 <<< M) - 1

theorem testBit_allOnes (M j : Nat) : (allOnes M).testBit j = decide (j < M) := by
  unfold allOnes
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

/-- Constant bit-plane equal to `b` on every lane `j < M`. -/
def cbP (ones : Nat) (b : Bool) : Nat := if b then ones else 0

theorem testBit_cbP {M j : Nat} (hj : j < M) (b : Bool) :
    (cbP (allOnes M) b).testBit j = b := by
  cases b <;> simp [cbP, testBit_allOnes, hj]

/-- One bit-sliced backward scan step (accumulating in reverse order). -/
def stepAux (ones : Nat) (p : Bool) (x0 x1 : Nat) : List Nat → List Nat → List Nat
  | [], acc =>
    let xn0 := cbP ones p ^^^ (x0 ||| x1)
    let xn1 := cbP ones (!p) ^^^ (xn0 ||| x0)
    let xn2 := cbP ones p ^^^ (xn1 ||| xn0)
    xn2 :: xn1 :: xn0 :: acc
  | yk :: rest, acc =>
    let xnew := yk ^^^ (x0 ||| x1)
    stepAux ones (!p) xnew x0 rest (xnew :: acc)

/-- One bit-sliced backward step on right-to-left planes `[y(R), ..., y(R - (n - 1))]`,
returning right-to-left planes `[x(R - 1), ..., x(R - (n + 3))]` of length `n + 3`. -/
def stepPlanes (ones : Nat) (pR : Bool) (planes : List Nat) : List Nat :=
  let x0 := cbP ones pR
  let x1 := cbP ones (!pR)
  (stepAux ones pR x0 x1 planes []).reverse

/-- `t`-fold iterated bit-sliced backward stepping. -/
def iterStep (ones : Nat) : Nat → Bool → List Nat → Bool × List Nat
  | 0, pR, ps => (pR, ps)
  | t + 1, pR, ps => iterStep ones t (!pR) (stepPlanes ones pR ps)

/-- Safe list lookup defaulting to `0`. -/
def getD0 : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getD0 xs k

theorem getD0_eq_getElem {xs : List Nat} {k : Nat} (hk : k < xs.length) :
    getD0 xs k = xs[k] := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih (by simpa using hk)

theorem getD0_eq_zero {xs : List Nat} {k : Nat} (hk : xs.length ≤ k) :
    getD0 xs k = 0 := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    cases k with
    | zero => simp at hk
    | succ k => exact ih (by simpa using hk)

/-- Convert right-to-left planes `[y(R), ..., y(Lmin)]` to left-to-right defect planes
`[y(Lmin) ^^ cb(Lmin), ..., y(R) ^^ cb(R)]`. -/
def rtlToLtrDiffs (ones : Nat) : Bool → List Nat → List Nat → List Nat
  | _, [], acc => acc
  | p, y :: ys, acc => rtlToLtrDiffs ones (!p) ys ((y ^^^ cbP ones p) :: acc)

/-- Scan left-to-right defect planes to accumulate the bitmask of lanes locked at some even
position `idx ≤ maxIdx`. -/
def scanLock (ones : Nat) (maxIdx : Nat) : Nat → Bool → Nat → Nat → List Nat → Nat
  | _, _, _, acc, [] => acc
  | idx, pPos, cleanLeft, acc, d0 :: rest =>
    let acc' :=
      if !pPos && decide (idx ≤ maxIdx) then
        let d1 := getD0 rest 0
        let d2 := getD0 rest 1
        let d3 := getD0 rest 2
        let d4 := getD0 rest 3
        let d5 := getD0 rest 4
        let d6 := getD0 rest 5
        let d7 := getD0 rest 6
        let d8 := getD0 rest 7
        let d9 := getD0 rest 8
        let lockHere :=
          cleanLeft &&&
          d0 &&& d1 &&& (ones ^^^ d2) &&&
          d3 &&& d4 &&& (ones ^^^ d5) &&&
          d6 &&& (ones ^^^ (d7 ^^^ d8)) &&& d9
        acc ||| lockHere
      else
        acc
    let cleanLeft' := cleanLeft &&& (ones ^^^ d0)
    scanLock ones maxIdx (idx + 1) (!pPos) cleanLeft' acc' rest

/-- Exact bit-plane representation invariant for a family `ys : Nat → Int → Bool` of `M`
configurations supported inside `[R - ps.length + 1, R]`. -/
def PlanesOk (M : Nat) (ys : Nat → Int → Bool) (R : Int) (ps : List Nat) : Prop :=
  (∀ j, j < M → ∀ i, R < i → ys j i = cb i) ∧
  (∀ j, j < M → ∀ i, i ≤ R - (ps.length : Int) → ys j i = cb i) ∧
  (∀ j, j < M → ∀ (k : Nat) (hk : k < ps.length), ps[k].testBit j = ys j (R - (k : Int)))

private theorem xor_not_left_parity (p : Bool) (n : Nat) :
    xor (!p) (decide (n % 2 = 1)) = xor p (decide ((n + 1) % 2 = 1)) := by
  have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h with h | h
  · have h1 : (n + 1) % 2 = 1 := by omega
    cases p <;> simp [h, h1]
  · have h1 : (n + 1) % 2 = 0 := by omega
    cases p <;> simp [h, h1]

private theorem stepAux_spec (M j : Nat) (hj : j < M) (f : Nat → Bool) (s : Bool × Bool) :
    ∀ (ps acc : List Nat) (k : Nat) (p : Bool) (x0 x1 : Nat),
      acc.length = k →
      (∀ r (hr : r < acc.reverse.length), acc.reverse[r].testBit j = (back f (r + 1) s).1) →
      x0.testBit j = (back f k s).1 →
      x1.testBit j = (back f k s).2 →
      (∀ r (hr : r < ps.length), ps[r].testBit j = f (k + r)) →
      (∀ d : Nat, d < 3 → f (k + ps.length + d) = xor p (decide ((ps.length + d) % 2 = 1))) →
      (stepAux (allOnes M) p x0 x1 ps acc).reverse.length = k + ps.length + 3 ∧
      ∀ r (hr : r < (stepAux (allOnes M) p x0 x1 ps acc).reverse.length),
        (stepAux (allOnes M) p x0 x1 ps acc).reverse[r].testBit j = (back f (r + 1) s).1
  | [], acc, k, p, x0, x1, hlen, hacc, hx0, hx1, _, hf => by
    simp only [stepAux, List.length_nil, Nat.add_zero] at hf ⊢
    have hf0 : f k = p := by simpa using hf 0 (by omega)
    have hf1 : f (k + 1) = !p := by
      have := hf 1 (by omega); simpa using this
    have hf2 : f (k + 2) = p := by
      have := hf 2 (by omega); simpa using this
    have hrev :
        ((cbP (allOnes M) p ^^^ ((cbP (allOnes M) (!p) ^^^ ((cbP (allOnes M) p ^^^ (x0 ||| x1)) ||| x0)) |||
          (cbP (allOnes M) p ^^^ (x0 ||| x1)))) ::
         (cbP (allOnes M) (!p) ^^^ ((cbP (allOnes M) p ^^^ (x0 ||| x1)) ||| x0)) ::
         (cbP (allOnes M) p ^^^ (x0 ||| x1)) :: acc).reverse =
        acc.reverse ++
          [cbP (allOnes M) p ^^^ (x0 ||| x1),
           cbP (allOnes M) (!p) ^^^ ((cbP (allOnes M) p ^^^ (x0 ||| x1)) ||| x0),
           cbP (allOnes M) p ^^^ ((cbP (allOnes M) (!p) ^^^ ((cbP (allOnes M) p ^^^ (x0 ||| x1)) ||| x0)) |||
             (cbP (allOnes M) p ^^^ (x0 ||| x1)))] := by
      simp [List.reverse_cons, List.append_assoc]
    have hlen' : acc.reverse.length = k := by simp [hlen]
    refine ⟨by rw [hrev, List.length_append, hlen']; rfl, ?_⟩
    intro r hr
    simp only [hrev] at hr ⊢
    by_cases hrk : r < acc.reverse.length
    · rw [List.getElem_append_left hrk]
      exact hacc r hrk
    · rw [List.getElem_append_right (by omega)]
      have hb1 : (cbP (allOnes M) p ^^^ (x0 ||| x1)).testBit j = (back f (k + 1) s).1 := by
        rw [Nat.testBit_xor, Nat.testBit_or, testBit_cbP hj, hx0, hx1, ← hf0]
        rfl
      have hb2 :
          (cbP (allOnes M) (!p) ^^^ ((cbP (allOnes M) p ^^^ (x0 ||| x1)) ||| x0)).testBit j =
            (back f (k + 2) s).1 := by
        rw [Nat.testBit_xor, Nat.testBit_or, testBit_cbP hj, hb1, hx0, ← hf1]
        rfl
      have hb3 :
          (cbP (allOnes M) p ^^^ ((cbP (allOnes M) (!p) ^^^ ((cbP (allOnes M) p ^^^ (x0 ||| x1)) ||| x0)) |||
            (cbP (allOnes M) p ^^^ (x0 ||| x1)))).testBit j =
            (back f (k + 3) s).1 := by
        rw [Nat.testBit_xor, Nat.testBit_or, testBit_cbP hj, hb2, hb1, ← hf2]
        rfl
      have hidx : r - acc.reverse.length < 3 := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hr; omega
      have hcase : r - acc.reverse.length = 0 ∨ r - acc.reverse.length = 1 ∨ r - acc.reverse.length = 2 := by omega
      rcases hcase with h0 | h1 | h2
      · have hr_eq : r = k := by omega
        subst hr_eq
        simp only [h0, List.getElem_cons_zero]
        exact hb1
      · have hr_eq : r = k + 1 := by omega
        subst hr_eq
        simp only [h1, List.getElem_cons_succ, List.getElem_cons_zero]
        exact hb2
      · have hr_eq : r = k + 2 := by omega
        subst hr_eq
        simp only [h2, List.getElem_cons_succ, List.getElem_cons_zero]
        exact hb3
  | yk :: rest, acc, k, p, x0, x1, hlen, hacc, hx0, hx1, hps, hf => by
    simp only [stepAux, List.length_cons] at hf ⊢
    let xnew := yk ^^^ (x0 ||| x1)
    have hxnew : xnew.testBit j = (back f (k + 1) s).1 := by
      have hy0 := hps 0 (by simp)
      simp only [List.getElem_cons_zero, Nat.add_zero] at hy0
      show (yk ^^^ (x0 ||| x1)).testBit j = xor (f k) ((back f k s).1 || (back f k s).2)
      rw [Nat.testBit_xor, Nat.testBit_or, hy0, hx0, hx1]
    have hacc' : ∀ r (hr : r < (xnew :: acc).reverse.length),
        (xnew :: acc).reverse[r].testBit j = (back f (r + 1) s).1 := by
      intro r hr
      simp only [List.reverse_cons] at hr ⊢
      by_cases hrk : r < acc.reverse.length
      · rw [List.getElem_append_left hrk]
        exact hacc r hrk
      · rw [List.getElem_append_right (by omega)]
        have hr_eq : r = k := by
          rw [List.length_append, List.length_singleton, List.length_reverse, hlen] at hr
          rw [List.length_reverse, hlen] at hrk
          omega
        simp [hr_eq, hxnew]
    have hih := stepAux_spec M j hj f s rest (xnew :: acc) (k + 1) (!p) xnew x0
      (by simp [hlen]) hacc' hxnew hx0
      (fun r hr => by
        have := hps (r + 1) (by simpa using hr)
        have hidx : k + (r + 1) = k + 1 + r := by omega
        rwa [hidx] at this)
      (fun d hd => by
        rw [show k + 1 + rest.length + d = k + (rest.length + 1) + d by omega, hf d hd,
          xor_not_left_parity p (rest.length + d),
          show rest.length + d + 1 = rest.length + 1 + d by omega])
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hih

theorem stepPlanes_length (ones : Nat) (pR : Bool) (ps : List Nat) :
    (stepPlanes ones pR ps).length = ps.length + 3 := by
  unfold stepPlanes
  have haux : ∀ (l acc : List Nat) (p : Bool) (x0 x1 : Nat),
      (stepAux ones p x0 x1 l acc).length = acc.length + l.length + 3 := by
    intro l
    induction l with
    | nil => intro acc p x0 x1; simp [stepAux]
    | cons y rest ih =>
      intro acc p x0 x1
      simp only [stepAux, ih, List.length_cons]
      omega
  rw [List.length_reverse, haux, List.length_nil, Nat.zero_add]

theorem stepPlanes_ok (M : Nat) (ys : Nat → Int → Bool) (R : Int) (ps : List Nat)
    (hok : PlanesOk M ys R ps) :
    PlanesOk M (fun j => pred (ys j) R) (R - 1) (stepPlanes (allOnes M) (cb R) ps) := by
  obtain ⟨hR, hL, hbits⟩ := hok
  have hlen : (stepPlanes (allOnes M) (cb R) ps).length = ps.length + 3 :=
    stepPlanes_length _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro j hj i hi
    exact pred_right (ys j) R i (by omega)
  · intro j hj i hi
    have hpre := pred_pre (ys j) R (hR j hj)
    exact pre_clean_left (pred (ys j) R) (ys j) (R - (ps.length : Int) + 1)
      (hpre.pre _) (fun k hk => hL j hj k (by omega)) i (by omega)
  · intro j hj k hk
    let f : Nat → Bool := fun n => ys j (R - (n : Int))
    have haux := stepAux_spec M j hj f (cb R, cb (R + 1)) ps [] 0 (cb R)
      (cbP (allOnes M) (cb R)) (cbP (allOnes M) (!cb R)) rfl
      (fun r hr => by simp at hr)
      (testBit_cbP hj (cb R))
      (by rw [testBit_cbP hj]; exact (cb_add_one R).symm)
      (fun r hr => by simpa [f] using hbits j hj r hr)
      (fun d _ => by
        simp only [Nat.zero_add, f]
        rw [hL j hj _ (by omega), cb_sub_nat]
        rfl)
    have hbit := haux.2 k (by simpa [stepPlanes] using hk)
    have hscan := pred_scan (ys j) R (k + 1)
    have hpred : (back f (k + 1) (cb R, cb (R + 1))).1 = pred (ys j) R (R - 1 - (k : Int)) := by
      have := congrArg Prod.fst hscan
      rw [show R - ((k + 1 : Nat) : Int) = R - 1 - (k : Int) by omega] at this
      exact this
    simpa [stepPlanes, hpred] using hbit

theorem iterStep_ok (M : Nat) (ys : Nat → Int → Bool) (R : Int) (ps : List Nat)
    (hok : PlanesOk M ys R ps) :
    ∀ t : Nat,
      (iterStep (allOnes M) t (cb R) ps).1 = cb (R - (t : Int)) ∧
      (iterStep (allOnes M) t (cb R) ps).2.length = ps.length + 3 * t ∧
      PlanesOk M (fun j => iterPred (ys j) R t) (R - (t : Int))
        (iterStep (allOnes M) t (cb R) ps).2
  | 0 => by
    simp only [iterStep, Int.natCast_zero, Int.sub_zero, Nat.mul_zero, Nat.add_zero]
    exact ⟨trivial, trivial, hok⟩
  | t + 1 => by
    simp only [iterStep]
    have hstep := stepPlanes_ok M ys R ps hok
    have hcb : (!cb R) = cb (R - 1) := (cb_sub_one R).symm
    rw [hcb]
    have hih := iterStep_ok M (fun j => pred (ys j) R) (R - 1)
      (stepPlanes (allOnes M) (cb R) ps) hstep t
    have hlen : (stepPlanes (allOnes M) (cb R) ps).length = ps.length + 3 :=
      stepPlanes_length _ _ _
    have hpred_shift : ∀ (u : Nat) (y : Int → Bool) (R' : Int),
        iterPred (pred y R') (R' - 1) u = iterPred y R' (u + 1) := by
      intro u
      induction u with
      | zero => intro y R'; simp [iterPred]
      | succ u ih =>
        intro y R'
        show pred (iterPred (pred y R') (R' - 1) u) (R' - 1 - (u : Int)) =
          pred (iterPred y R' (u + 1)) (R' - ((u + 1 : Nat) : Int))
        rw [ih, show R' - 1 - (u : Int) = R' - ((u + 1 : Nat) : Int) by omega]
    have hsub : R - 1 - (t : Int) = R - ((t + 1 : Nat) : Int) := by omega
    refine ⟨by rw [hih.1, hsub], by rw [hih.2.1, hlen]; omega, ?_⟩
    have hok' := hih.2.2
    rw [hsub] at hok'
    have hfn : (fun j => iterPred (pred (ys j) R) (R - 1) t) =
        (fun j => iterPred (ys j) R (t + 1)) := by
      funext j; exact hpred_shift t (ys j) R
    rwa [hfn] at hok'

private theorem rtlToLtrDiffs_spec (M j : Nat) (hj : j < M) (y : Int → Bool) :
    ∀ (ps acc : List Nat) (R : Int),
      (∀ k (hk : k < ps.length), ps[k].testBit j = y (R - (k : Int))) →
      (∀ k (hk : k < acc.length), acc[k].testBit j = xor (y (R + 1 + (k : Int))) (cb (R + 1 + (k : Int)))) →
      (rtlToLtrDiffs (allOnes M) (cb R) ps acc).length = ps.length + acc.length ∧
      ∀ k (hk : k < (rtlToLtrDiffs (allOnes M) (cb R) ps acc).length),
        (rtlToLtrDiffs (allOnes M) (cb R) ps acc)[k].testBit j =
          xor (y (R - (ps.length : Int) + 1 + (k : Int)))
              (cb (R - (ps.length : Int) + 1 + (k : Int)))
  | [], acc, R, _, hacc => by
    simp only [rtlToLtrDiffs, List.length_nil, Nat.zero_add, Int.natCast_zero, Int.sub_zero]
    exact ⟨trivial, hacc⟩
  | p :: rest, acc, R, hps, hacc => by
    simp only [rtlToLtrDiffs, List.length_cons]
    have hcb : (!cb R) = cb (R - 1) := (cb_sub_one R).symm
    have hacc' : ∀ k (hk : k < ((p ^^^ cbP (allOnes M) (cb R)) :: acc).length),
        ((p ^^^ cbP (allOnes M) (cb R)) :: acc)[k].testBit j =
          xor (y (R - 1 + 1 + (k : Int))) (cb (R - 1 + 1 + (k : Int))) := by
      intro k hk
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero, Int.natCast_zero, Int.add_zero,
          show R - 1 + 1 = R by omega]
        rw [Nat.testBit_xor, testBit_cbP hj]
        have hp0 := hps 0 (by simp)
        simp only [List.getElem_cons_zero, Int.natCast_zero, Int.sub_zero] at hp0
        rw [hp0]
      | succ k =>
        simp only [List.getElem_cons_succ]
        rw [show R - 1 + 1 + ((k + 1 : Nat) : Int) = R + 1 + (k : Int) by omega]
        exact hacc k (by simpa using hk)
    have hih := rtlToLtrDiffs_spec M j hj y rest ((p ^^^ cbP (allOnes M) (cb R)) :: acc) (R - 1)
      (fun k hk => by
        have := hps (k + 1) (by simpa using hk)
        have hpos : R - ((k + 1 : Nat) : Int) = R - 1 - (k : Int) := by omega
        rw [hpos] at this
        exact this)
      hacc'
    simp only [hcb]
    refine ⟨by rw [hih.1, List.length_cons]; omega, fun k hk => ?_⟩
    have := hih.2 k hk
    rwa [show R - 1 - (rest.length : Int) + 1 + (k : Int) =
      R - ((rest.length + 1 : Nat) : Int) + 1 + (k : Int) by omega] at this

private theorem lockAt_of_diff_bits {y : Int → Bool} {pos : Int} (h2 : pos % 2 = 0)
    (hclean : ∀ i, i < pos → y i = cb i)
    (hd : ∀ k : Nat, k < 10 →
      (xor (y (pos + (k : Int))) (cb (pos + (k : Int)))) = letter (xor (y (pos + 7)) (cb (pos + 7))) k) :
    LockAt (xor (y (pos + 7)) (cb (pos + 7))) y pos := by
  refine ⟨h2, hclean, fun k hk => ?_⟩
  have h := hd k hk
  cases hc : cb (pos + (k : Int)) <;> cases hy : y (pos + (k : Int)) <;>
    simp_all [Bool.xor_comm]

private theorem scanLock_sound (M j : Nat) (hj : j < M) (y : Int → Bool) (Lmin : Int)
    (maxIdx : Nat) :
    ∀ (ds : List Nat) (idx : Nat) (cleanLeft acc : Nat),
      (∀ k (hk : k < ds.length),
        ds[k].testBit j = xor (y (Lmin + (idx : Int) + (k : Int))) (cb (Lmin + (idx : Int) + (k : Int)))) →
      (∀ i, Lmin + (idx : Int) + (ds.length : Int) ≤ i → y i = cb i) →
      (cleanLeft.testBit j = true → ∀ i, i < Lmin + (idx : Int) → y i = cb i) →
      (acc.testBit j = true → ∃ L, Lock y L ∧ L ≤ Lmin + (maxIdx : Int)) →
      (scanLock (allOnes M) maxIdx idx (cb (Lmin + (idx : Int))) cleanLeft acc ds).testBit j = true →
      ∃ L, Lock y L ∧ L ≤ Lmin + (maxIdx : Int)
  | [], _, _, _, _, _, _, hacc, hres => hacc hres
  | d0 :: rest, idx, cleanLeft, acc, hds, hright, hclean, hacc, hres => by
    unfold scanLock at hres
    dsimp only at hres
    have hcb1 : (!cb (Lmin + (idx : Int))) = cb (Lmin + ((idx + 1 : Nat) : Int)) := by
      rw [show Lmin + ((idx + 1 : Nat) : Int) = Lmin + (idx : Int) + 1 by omega, cb_add_one]
    have hget : ∀ k : Nat, (getD0 (d0 :: rest) k).testBit j =
        xor (y (Lmin + (idx : Int) + (k : Int))) (cb (Lmin + (idx : Int) + (k : Int))) := by
      intro k
      by_cases hk : k < (d0 :: rest).length
      · rw [getD0_eq_getElem hk]; exact hds k hk
      · rw [getD0_eq_zero (by omega), Nat.zero_testBit, hright _ (by omega)]
        cases cb (Lmin + (idx : Int) + (k : Int)) <;> rfl
    have hget_rest : ∀ k : Nat, (getD0 rest k).testBit j =
        xor (y (Lmin + (idx : Int) + ((k + 1 : Nat) : Int)))
            (cb (Lmin + (idx : Int) + ((k + 1 : Nat) : Int))) := by
      intro k
      exact hget (k + 1)
    have hd0 : d0.testBit j = xor (y (Lmin + (idx : Int))) (cb (Lmin + (idx : Int))) := by
      simpa [getD0] using hget 0
    let acc' :=
      if !cb (Lmin + (idx : Int)) && decide (idx ≤ maxIdx) then
        let d1 := getD0 rest 0
        let d2 := getD0 rest 1
        let d3 := getD0 rest 2
        let d4 := getD0 rest 3
        let d5 := getD0 rest 4
        let d6 := getD0 rest 5
        let d7 := getD0 rest 6
        let d8 := getD0 rest 7
        let d9 := getD0 rest 8
        let lockHere :=
          cleanLeft &&&
          d0 &&& d1 &&& (allOnes M ^^^ d2) &&&
          d3 &&& d4 &&& (allOnes M ^^^ d5) &&&
          d6 &&& (allOnes M ^^^ (d7 ^^^ d8)) &&& d9
        acc ||| lockHere
      else
        acc
    have hacc' : acc'.testBit j = true → ∃ L, Lock y L ∧ L ≤ Lmin + (maxIdx : Int) := by
      intro hbit
      dsimp only [acc'] at hbit
      split at hbit
      · rename_i hcond
        rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
        rw [Nat.testBit_or, Bool.or_eq_true] at hbit
        rcases hbit with hbit | hlock
        · exact hacc hbit
        · simp only [Nat.testBit_and, Nat.testBit_xor, testBit_allOnes, hj, decide_true,
            Bool.and_eq_true, Bool.true_xor, Bool.not_eq_true'] at hlock
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hcl, hb0⟩, hb1⟩, hb2⟩, hb3⟩, hb4⟩, hb5⟩, hb6⟩, hb78⟩, hb9⟩ := hlock
          have h2 : (Lmin + (idx : Int)) % 2 = 0 := by
            unfold cb at hcond
            have hmod : (Lmin + (idx : Int)) % 2 = 0 ∨ (Lmin + (idx : Int)) % 2 = 1 := by omega
            rcases hmod with hm | hm
            · exact hm
            · simp [hm] at hcond
          have hbit78 : (getD0 rest 6).testBit j = (getD0 rest 7).testBit j := by
            revert hb78
            cases (getD0 rest 6).testBit j <;> cases (getD0 rest 7).testBit j <;> decide
          refine ⟨Lmin + (idx : Int), ⟨_, lockAt_of_diff_bits h2 (hclean hcl) ?_⟩, by omega⟩
          intro k hk
          have h7eq : xor (y (Lmin + (idx : Int) + 7)) (cb (Lmin + (idx : Int) + 7)) =
              (getD0 rest 6).testBit j := by
            simpa using (hget_rest 6).symm
          rw [h7eq]
          match k with
          | 0 => simpa [letter, hd0] using hb0
          | 1 => simpa [letter, hget_rest 0] using hb1
          | 2 => simpa [letter, hget_rest 1] using hb2
          | 3 => simpa [letter, hget_rest 2] using hb3
          | 4 => simpa [letter, hget_rest 3] using hb4
          | 5 => simpa [letter, hget_rest 4] using hb5
          | 6 => simpa [letter, hget_rest 5] using hb6
          | 7 => simpa [letter] using (hget_rest 6).symm
          | 8 =>
            have h8' := hget_rest 7
            rw [← hbit78] at h8'
            simpa [letter] using h8'.symm
          | 9 => simpa [letter, hget_rest 8] using hb9
          | k + 10 => omega
      · exact hacc hbit
    have hclean' : (cleanLeft &&& (allOnes M ^^^ d0)).testBit j = true →
        ∀ i, i < Lmin + ((idx + 1 : Nat) : Int) → y i = cb i := by
      intro hcl' i hi
      simp only [Nat.testBit_and, Nat.testBit_xor, testBit_allOnes, hj, decide_true,
        Bool.and_eq_true, Bool.true_xor, Bool.not_eq_true'] at hcl'
      by_cases hlt : i < Lmin + (idx : Int)
      · exact hclean hcl'.1 i hlt
      · have heq : i = Lmin + (idx : Int) := by omega
        subst heq
        have hd0f := hcl'.2
        rw [hd0] at hd0f
        revert hd0f
        cases y (Lmin + (idx : Int)) <;> cases cb (Lmin + (idx : Int)) <;> decide
    have hres' :
        (scanLock (allOnes M) maxIdx (idx + 1) (cb (Lmin + ((idx + 1 : Nat) : Int)))
          (cleanLeft &&& (allOnes M ^^^ d0)) acc' rest).testBit j = true := by
      rw [← hcb1]
      exact hres
    exact scanLock_sound M j hj y Lmin maxIdx rest (idx + 1)
      (cleanLeft &&& (allOnes M ^^^ d0)) acc'
      (fun k hk => by
        have := hds (k + 1) (by simpa using hk)
        have hpos : Lmin + (idx : Int) + ((k + 1 : Nat) : Int) =
            Lmin + ((idx + 1 : Nat) : Int) + (k : Int) := by omega
        rw [hpos] at this
        exact this)
      (fun i hi => hright i (by simp only [List.length_cons] at hi ⊢; omega))
      hclean' hacc' hres'

/-- Soundness theorem for the bit-sliced backward lock checker:
if `PlanesOk M ys R0 ps0` and `scanLock` after `T` steps returns `allOnes M`, then every lane
`j < M` satisfies `∃ L, Lock (iterPred (ys j) R0 T) L ∧ L ≤ R0 - (ps0.length + 4 * T) + 1 + maxIdx`. -/
theorem bitSliced_lock_sound (M T maxIdx : Nat) (ys : Nat → Int → Bool) (R0 : Int)
    (ps0 : List Nat) (hok : PlanesOk M ys R0 ps0)
    (hcheck :
      let ones := allOnes M
      let res := iterStep ones T (cb R0) ps0
      let diffs := rtlToLtrDiffs ones res.1 res.2 []
      let pLmin := cb (R0 - (T : Int) - ((ps0.length + 3 * T : Nat) : Int) + 1)
      scanLock ones maxIdx 0 pLmin ones 0 diffs == ones) :
    ∀ j, j < M →
      ∃ L, Lock (iterPred (ys j) R0 T) L ∧
        L ≤ R0 - (T : Int) - ((ps0.length + 3 * T : Nat) : Int) + 1 + (maxIdx : Int) := by
  intro j hj
  have hiter := iterStep_ok M ys R0 ps0 hok T
  let res := iterStep (allOnes M) T (cb R0) ps0
  have hp1 : res.1 = cb (R0 - (T : Int)) := hiter.1
  have hlen : res.2.length = ps0.length + 3 * T := hiter.2.1
  have hokT : PlanesOk M (fun k => iterPred (ys k) R0 T) (R0 - (T : Int)) res.2 := hiter.2.2
  let Lmin : Int := R0 - (T : Int) - ((ps0.length + 3 * T : Nat) : Int) + 1
  have hdiffs := rtlToLtrDiffs_spec M j hj (iterPred (ys j) R0 T) res.2 [] (R0 - (T : Int))
    (fun k hk => hokT.2.2 j hj k hk) (fun k hk => by simp at hk)
  have hscan_eq : scanLock (allOnes M) maxIdx 0 (cb Lmin) (allOnes M) 0
      (rtlToLtrDiffs (allOnes M) res.1 res.2 []) = allOnes M := by
    simpa [Lmin, res] using hcheck
  have hbit : (scanLock (allOnes M) maxIdx 0 (cb (Lmin + ((0 : Nat) : Int))) (allOnes M) 0
      (rtlToLtrDiffs (allOnes M) (cb (R0 - (T : Int))) res.2 [])).testBit j = true := by
    rw [Int.natCast_zero, Int.add_zero, ← hp1, hscan_eq, testBit_allOnes, decide_eq_true hj]
  exact scanLock_sound M j hj (iterPred (ys j) R0 T) Lmin maxIdx
    (rtlToLtrDiffs (allOnes M) (cb (R0 - (T : Int))) res.2 []) 0 (allOnes M) 0
    (fun k hk => by
      have := hdiffs.2 k hk
      simpa [Lmin, hlen, Int.add_zero] using this)
    (fun i hi => hokT.1 j hj i (by rw [hdiffs.1, hlen, List.length_nil] at hi; omega))
    (fun _ i hi => hokT.2.1 j hj i (by rw [hlen]; omega))
    (fun h0 => by simp at h0)
    hbit

/-- Lane-0 bit at position `k` of a defect plane list. -/
def bit0 (ds : List Nat) (k : Nat) : Bool := (getD0 ds k).testBit 0

/-- Check that lane 0 is `false` on the first `idx` entries of `ds`. -/
def allZeroBefore0 : Nat → List Nat → Bool
  | 0, _ => true
  | _ + 1, [] => true
  | k + 1, d :: rest => !d.testBit 0 && allZeroBefore0 k rest

theorem allZeroBefore0_sound : ∀ (idx : Nat) (ds : List Nat),
    allZeroBefore0 idx ds = true → ∀ k, k < idx → bit0 ds k = false
  | 0, _, _, _, hk => by omega
  | _ + 1, [], _, k, _ => by cases k <;> simp [bit0, getD0]
  | idx + 1, d :: rest, h, k, hk => by
    simp only [allZeroBefore0, Bool.and_eq_true, Bool.not_eq_true'] at h
    cases k with
    | zero => exact h.1
    | succ k => exact allZeroBefore0_sound idx rest h.2 k (by omega)

/-- Check that lane 0 satisfies the 10-bit lock word at `idx` with even parity (`pPos = false`). -/
def lockWordOk1 (idx : Nat) (pPos : Bool) (ds : List Nat) : Bool :=
  !pPos &&
  bit0 ds idx && bit0 ds (idx + 1) && !bit0 ds (idx + 2) &&
  bit0 ds (idx + 3) && bit0 ds (idx + 4) && !bit0 ds (idx + 5) &&
  bit0 ds (idx + 6) && (bit0 ds (idx + 7) == bit0 ds (idx + 8)) &&
  bit0 ds (idx + 9)

/-- Check that lane 0 is locked at exact index `idx`. -/
def checkLockAt1 (idx : Nat) (pPos : Bool) (ds : List Nat) : Bool :=
  allZeroBefore0 idx ds && lockWordOk1 idx pPos ds

/-- Check that lane 0 has its leftmost defect at `idx` and fails the lock condition at `idx`. -/
def checkNotLocked1 (idx : Nat) (pPos : Bool) (ds : List Nat) : Bool :=
  allZeroBefore0 idx ds && bit0 ds idx && !lockWordOk1 idx pPos ds

theorem singleLane_lockAt_sound (T idx : Nat) (y : Int → Bool) (R0 : Int) (ps0 : List Nat)
    (hok : PlanesOk 1 (fun _ => y) R0 ps0)
    (hcheck :
      let res := iterStep (allOnes 1) T (cb R0) ps0
      let diffs := rtlToLtrDiffs (allOnes 1) res.1 res.2 []
      let pPos := cb (R0 - (T : Int) - ((ps0.length + 3 * T : Nat) : Int) + 1 + (idx : Int))
      checkLockAt1 idx pPos diffs = true) :
    Lock (iterPred y R0 T)
      (R0 - (T : Int) - ((ps0.length + 3 * T : Nat) : Int) + 1 + (idx : Int)) := by
  have hiter := iterStep_ok 1 (fun _ => y) R0 ps0 hok T
  let res := iterStep (allOnes 1) T (cb R0) ps0
  have hp1 : res.1 = cb (R0 - (T : Int)) := hiter.1
  have hlen : res.2.length = ps0.length + 3 * T := hiter.2.1
  have hokT := hiter.2.2
  let Lmin : Int := R0 - (T : Int) - ((ps0.length + 3 * T : Nat) : Int) + 1
  let ds := rtlToLtrDiffs (allOnes 1) (cb (R0 - (T : Int))) res.2 []
  have hdiffs := rtlToLtrDiffs_spec 1 0 (by omega) (iterPred y R0 T) res.2 [] (R0 - (T : Int))
    (fun k hk => hokT.2.2 0 (by omega) k hk) (fun k hk => by simp at hk)
  have hget : ∀ k : Nat, bit0 ds k =
      xor (iterPred y R0 T (Lmin + (k : Int))) (cb (Lmin + (k : Int))) := by
    intro k
    unfold bit0
    by_cases hk : k < ds.length
    · rw [getD0_eq_getElem hk]
      have := hdiffs.2 k hk
      simpa [Lmin, hlen, ds] using this
    · rw [getD0_eq_zero (by omega), Nat.zero_testBit]
      have hlen_ds : ds.length = ps0.length + 3 * T := by
        simpa [ds, hlen] using hdiffs.1
      have hcb_r : iterPred y R0 T (Lmin + (k : Int)) = cb (Lmin + (k : Int)) :=
        hokT.1 0 (by omega) (Lmin + (k : Int)) (by dsimp only [Lmin]; omega)
      rw [hcb_r]
      cases cb (Lmin + (k : Int)) <;> rfl
  have hc : checkLockAt1 idx (cb (Lmin + (idx : Int))) ds = true := by
    simpa [Lmin, res, ds, hp1] using hcheck
  simp only [checkLockAt1, lockWordOk1, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
  obtain ⟨hzb, ⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hb0⟩, hb1⟩, hb2⟩, hb3⟩, hb4⟩, hb5⟩, hb6⟩, hb78⟩, hb9⟩⟩ := hc
  have h2 : (Lmin + (idx : Int)) % 2 = 0 := by
    unfold cb at hp
    have hmod : (Lmin + (idx : Int)) % 2 = 0 ∨ (Lmin + (idx : Int)) % 2 = 1 := by omega
    rcases hmod with hm | hm
    · exact hm
    · simp [hm] at hp
  have hclean : ∀ i, i < Lmin + (idx : Int) → iterPred y R0 T i = cb i := by
    intro i hi
    by_cases hlt : i < Lmin
    · exact hokT.2.1 0 (by omega) i (by rw [hlen]; omega)
    · let k : Nat := (i - Lmin).toNat
      have hk : k < idx := by omega
      have h0 := allZeroBefore0_sound idx ds hzb k hk
      have htb := hget k
      rw [h0, show Lmin + (k : Int) = i by omega] at htb
      revert htb
      cases iterPred y R0 T i <;> cases cb i <;> decide
  refine ⟨_, lockAt_of_diff_bits h2 hclean ?_⟩
  intro k hk
  have hgk : ∀ d : Nat, xor (iterPred y R0 T (Lmin + (idx : Int) + (d : Int)))
      (cb (Lmin + (idx : Int) + (d : Int))) = bit0 ds (idx + d) := by
    intro d
    rw [show Lmin + (idx : Int) + (d : Int) = Lmin + ((idx + d : Nat) : Int) by omega]
    exact (hget (idx + d)).symm
  have h7 : xor (iterPred y R0 T (Lmin + (idx : Int) + 7))
      (cb (Lmin + (idx : Int) + 7)) = bit0 ds (idx + 7) := hgk 7
  dsimp only [Lmin] at h7 hgk ⊢
  rw [h7]
  match k with
  | 0 => rw [hgk 0]; simp [letter, hb0]
  | 1 => rw [hgk 1]; simp [letter, hb1]
  | 2 => rw [hgk 2]; simp [letter, hb2]
  | 3 => rw [hgk 3]; simp [letter, hb3]
  | 4 => rw [hgk 4]; simp [letter, hb4]
  | 5 => rw [hgk 5]; simp [letter, hb5]
  | 6 => rw [hgk 6]; simp [letter, hb6]
  | 7 => rw [hgk 7]; rfl
  | 8 => rw [hgk 8, ← hb78]; rfl
  | 9 => rw [hgk 9]; simp [letter, hb9]
  | k + 10 => omega

theorem singleLane_notLocked_sound (T idx : Nat) (y : Int → Bool) (R0 : Int) (ps0 : List Nat)
    (hok : PlanesOk 1 (fun _ => y) R0 ps0)
    (hcheck :
      let res := iterStep (allOnes 1) T (cb R0) ps0
      let diffs := rtlToLtrDiffs (allOnes 1) res.1 res.2 []
      let pPos := cb (R0 - (T : Int) - ((ps0.length + 3 * T : Nat) : Int) + 1 + (idx : Int))
      checkNotLocked1 idx pPos diffs = true) :
    ¬ ∃ L, Lock (iterPred y R0 T) L := by
  have hiter := iterStep_ok 1 (fun _ => y) R0 ps0 hok T
  let res := iterStep (allOnes 1) T (cb R0) ps0
  have hp1 : res.1 = cb (R0 - (T : Int)) := hiter.1
  have hlen : res.2.length = ps0.length + 3 * T := hiter.2.1
  have hokT := hiter.2.2
  let Lmin : Int := R0 - (T : Int) - ((ps0.length + 3 * T : Nat) : Int) + 1
  let ds := rtlToLtrDiffs (allOnes 1) (cb (R0 - (T : Int))) res.2 []
  have hdiffs := rtlToLtrDiffs_spec 1 0 (by omega) (iterPred y R0 T) res.2 [] (R0 - (T : Int))
    (fun k hk => hokT.2.2 0 (by omega) k hk) (fun k hk => by simp at hk)
  have hget : ∀ k : Nat, bit0 ds k =
      xor (iterPred y R0 T (Lmin + (k : Int))) (cb (Lmin + (k : Int))) := by
    intro k
    unfold bit0
    by_cases hk : k < ds.length
    · rw [getD0_eq_getElem hk]
      have := hdiffs.2 k hk
      simpa [Lmin, hlen, ds] using this
    · rw [getD0_eq_zero (by omega), Nat.zero_testBit]
      have hlen_ds : ds.length = ps0.length + 3 * T := by
        simpa [ds, hlen] using hdiffs.1
      have hcb_r : iterPred y R0 T (Lmin + (k : Int)) = cb (Lmin + (k : Int)) :=
        hokT.1 0 (by omega) (Lmin + (k : Int)) (by dsimp only [Lmin]; omega)
      rw [hcb_r]
      cases cb (Lmin + (k : Int)) <;> rfl
  have hc : checkNotLocked1 idx (cb (Lmin + (idx : Int))) ds = true := by
    simpa [Lmin, res, ds, hp1] using hcheck
  simp only [checkNotLocked1, Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨hzb, hd_idx⟩, hfail⟩ := hc
  have hclean : ∀ i, i < Lmin + (idx : Int) → iterPred y R0 T i = cb i := by
    intro i hi
    by_cases hlt : i < Lmin
    · exact hokT.2.1 0 (by omega) i (by rw [hlen]; omega)
    · let k : Nat := (i - Lmin).toNat
      have hk : k < idx := by omega
      have h0 := allZeroBefore0_sound idx ds hzb k hk
      have htb := hget k
      rw [h0, show Lmin + (k : Int) = i by omega] at htb
      revert htb
      cases iterPred y R0 T i <;> cases cb i <;> decide
  have hflip : iterPred y R0 T (Lmin + (idx : Int)) = !cb (Lmin + (idx : Int)) := by
    have htb := hget idx
    rw [hd_idx] at htb
    revert htb
    cases iterPred y R0 T (Lmin + (idx : Int)) <;> cases cb (Lmin + (idx : Int)) <;> decide
  rintro ⟨L, hlock⟩
  have hfront := lock_front hlock
  have hL_eq : L = Lmin + (idx : Int) := by
    by_cases hEq : L = Lmin + (idx : Int)
    · exact hEq
    · exfalso
      rcases Int.lt_or_gt_of_ne hEq with hlt | hgt
      · have h1 := hclean L hlt
        have h2 := hfront.2
        rw [h1] at h2
        cases cb L <;> simp at h2
      · have h1 := hfront.1 (Lmin + (idx : Int)) hgt
        rw [h1] at hflip
        cases cb (Lmin + (idx : Int)) <;> simp at hflip
  subst hL_eq
  obtain ⟨a, h2, _, hword⟩ := hlock
  have hp_false : cb (Lmin + (idx : Int)) = false := by
    unfold cb; simp [h2]
  have hbit_eq : ∀ d : Nat, d < 10 → bit0 ds (idx + d) = letter a d := by
    intro d hd
    rw [hget (idx + d), show Lmin + ((idx + d : Nat) : Int) = Lmin + (idx : Int) + (d : Int) by omega,
      hword d hd]
    cases cb (Lmin + (idx : Int) + (d : Int)) <;> cases letter a d <;> rfl
  have hok_true : lockWordOk1 idx (cb (Lmin + (idx : Int))) ds = true := by
    unfold lockWordOk1
    have hb0 : bit0 ds idx = letter a 0 := by simpa using hbit_eq 0 (by omega)
    rw [hp_false, hb0, hbit_eq 1 (by omega), hbit_eq 2 (by omega),
      hbit_eq 3 (by omega), hbit_eq 4 (by omega), hbit_eq 5 (by omega), hbit_eq 6 (by omega),
      hbit_eq 7 (by omega), hbit_eq 8 (by omega), hbit_eq 9 (by omega)]
    cases a <;> rfl
  rw [hok_true] at hfail
  cases hfail

/-- Single-cell perturbation of `cb` at position `A`. -/
def flip1 (A : Int) (i : Int) : Bool := if i = A then !cb i else cb i

/-- Two-cell perturbation of `cb` at positions `A` and `B`. -/
def flip2 (A B : Int) (i : Int) : Bool := if i = A ∨ i = B then !cb i else cb i

theorem flip1_shift (A d : Int) (hd : d % 2 = 0) :
    shiftCfg d (flip1 A) = flip1 (A - d) := by
  funext i
  unfold shiftCfg flip1
  split <;> split <;> first | omega | rw [cb_add_even hd]

theorem flip2_shift (A B d : Int) (hd : d % 2 = 0) :
    shiftCfg d (flip2 A B) = flip2 (A - d) (B - d) := by
  funext i
  unfold shiftCfg flip2
  split <;> split <;> first | omega | rw [cb_add_even hd]

private theorem flip1_0_planesOk : PlanesOk 1 (fun _ => flip1 0) 0 [1] := by
  refine ⟨fun j hj i hi => ?_, fun j hj i hi => ?_, fun j hj k hk => ?_⟩
  · unfold flip1; simp [show i ≠ 0 by omega]
  · simp only [List.length_cons, List.length_nil] at hi
    unfold flip1; simp [show i ≠ 0 by omega]
  · have hj0 : j = 0 := by omega
    have hk0 : k = 0 := by simp at hk; exact hk
    subst hj0; subst hk0; simp [flip1, cb]

private theorem flip1_1_planesOk : PlanesOk 1 (fun _ => flip1 1) 1 [0] := by
  refine ⟨fun j hj i hi => ?_, fun j hj i hi => ?_, fun j hj k hk => ?_⟩
  · unfold flip1; simp [show i ≠ 1 by omega]
  · simp only [List.length_cons, List.length_nil] at hi
    unfold flip1; simp [show i ≠ 1 by omega]
  · have hj0 : j = 0 := by omega
    have hk0 : k = 0 := by simp at hk; exact hk
    subst hj0; subst hk0; simp [flip1, cb]

private theorem check_flip1_0_lock10 :
    let res := iterStep (allOnes 1) 10 (cb 0) [1]
    let diffs := rtlToLtrDiffs (allOnes 1) res.1 res.2 []
    let pPos := cb ((0 : Int) - (10 : Int) - ((1 + 3 * 10 : Nat) : Int) + 1 + (18 : Int))
    checkLockAt1 18 pPos diffs = true := by decide +kernel

private theorem check_flip1_1_lock11 :
    let res := iterStep (allOnes 1) 11 (cb 1) [0]
    let diffs := rtlToLtrDiffs (allOnes 1) res.1 res.2 []
    let pPos := cb ((1 : Int) - (11 : Int) - ((1 + 3 * 11 : Nat) : Int) + 1 + (21 : Int))
    checkLockAt1 21 pPos diffs = true := by decide +kernel

private theorem flip1_0_iterPred_lock10 : Lock (iterPred (flip1 0) 0 10) (-22) := by
  have h := singleLane_lockAt_sound 10 18 (flip1 0) 0 [1] flip1_0_planesOk check_flip1_0_lock10
  simpa using h

private theorem flip1_1_iterPred_lock11 : Lock (iterPred (flip1 1) 1 11) (-22) := by
  have h := singleLane_lockAt_sound 11 21 (flip1 1) 1 [0] flip1_1_planesOk check_flip1_1_lock11
  simpa using h

/-- Every `t`-step preimage (`t ≥ 10`) of a single-cell perturbation at an even position `A` is
locked at `A - 22 - 4 * (t - 10)`. -/
theorem single_cell_even_lock (A : Int) (hA : A % 2 = 0) (t : Nat) (ht : 10 ≤ t)
    (x : Int → Bool) (hevol : evol x t = flip1 A) :
    Lock x (A - 22 - 4 * ((t - 10 : Nat) : Int)) := by
  let x10 := evol x (t - 10)
  have he10 : evol x10 10 = flip1 A := by
    have := evol_add x (t - 10) 10
    rw [show t - 10 + 10 = t by omega, hevol] at this
    exact this.symm
  let ref := shiftCfg (-A) (iterPred (flip1 0) 0 10)
  have href_evol : evol ref 10 = flip1 A := by
    funext i
    rw [evol_shift (-A), evol_iterPred (flip1 0) 0 (fun j hj => by unfold flip1; simp [show j ≠ 0 by omega]) 10]
    have hsh := congrFun (flip1_shift 0 (-A) (by omega)) i
    simpa [shiftCfg] using hsh
  have hx10_eq : x10 = ref :=
    evol_unique_of_cb_right 10 x10 ref A (by rw [he10, href_evol])
      (fun i hi => by rw [he10]; unfold flip1; simp [show i ≠ A by omega])
  have hlock10 : Lock x10 (A - 22) := by
    rw [hx10_eq]
    have h := lock_shift (d := -A) (by omega) flip1_0_iterPred_lock10
    rwa [show (-22 : Int) - -A = A - 22 by omega] at h
  exact lock_run x (t - 10) (A - 22) hlock10

/-- Every `t`-step preimage (`t ≥ 11`) of a single-cell perturbation at an odd position `A` is
locked at `A - 23 - 4 * (t - 11)`. -/
theorem single_cell_odd_lock (A : Int) (hA : A % 2 = 1) (t : Nat) (ht : 11 ≤ t)
    (x : Int → Bool) (hevol : evol x t = flip1 A) :
    Lock x (A - 23 - 4 * ((t - 11 : Nat) : Int)) := by
  let x11 := evol x (t - 11)
  have he11 : evol x11 11 = flip1 A := by
    have := evol_add x (t - 11) 11
    rw [show t - 11 + 11 = t by omega, hevol] at this
    exact this.symm
  let d : Int := 1 - A
  have hd : d % 2 = 0 := by omega
  let ref := shiftCfg d (iterPred (flip1 1) 1 11)
  have href_evol : evol ref 11 = flip1 A := by
    funext i
    rw [evol_shift d, evol_iterPred (flip1 1) 1 (fun j hj => by unfold flip1; simp [show j ≠ 1 by omega]) 11]
    have hsh := congrFun (flip1_shift 1 d hd) i
    have hA' : 1 - d = A := by omega
    simpa [shiftCfg, hA'] using hsh
  have hx11_eq : x11 = ref :=
    evol_unique_of_cb_right 11 x11 ref A (by rw [he11, href_evol])
      (fun i hi => by rw [he11]; unfold flip1; simp [show i ≠ A by omega])
  have hlock11 : Lock x11 (A - 23) := by
    rw [hx11_eq]
    have h := lock_shift (d := d) hd flip1_1_iterPred_lock11
    rwa [show (-22 : Int) - d = A - 23 by omega] at h
  exact lock_run x (t - 11) (A - 23) hlock11

/-- Screened single-cell cone (even anchor): for any whole-line configuration `x` (arbitrary right
tail allowed), if `evol x 10` is `cb` left of `A`, `!cb A` at `A`, and `cb` on `[A + 1, A + 32]`,
then `Lock x (A - 22)`. -/
theorem screened_single_cell_even_locked (A : Int) (hA : A % 2 = 0) (x : Int → Bool)
    (hleft : ∀ i, i < A → evol x 10 i = cb i)
    (hflip : evol x 10 A = !cb A)
    (hgap : ∀ i, A < i → i ≤ A + 32 → evol x 10 i = cb i) :
    Lock x (A - 22) := by
  let ref := shiftCfg (-A) (iterPred (flip1 0) 0 10)
  have href_evol : evol ref 10 = flip1 A := by
    funext i
    rw [evol_shift (-A), evol_iterPred (flip1 0) 0 (fun j hj => by unfold flip1; simp [show j ≠ 0 by omega]) 10]
    have hsh := congrFun (flip1_shift 0 (-A) (by omega)) i
    simpa [shiftCfg] using hsh
  have href_lock : Lock ref (A - 22) := by
    have h := lock_shift (d := -A) (by omega) flip1_0_iterPred_lock10
    rwa [show (-22 : Int) - -A = A - 22 by omega] at h
  exact evol_lock_of_screened_cluster 10 x ref A (A - 22) (by omega)
    (fun i hi => by
      rw [href_evol]; unfold flip1
      by_cases hEq : i = A
      · subst hEq; simp [hflip]
      · simp [hEq, hleft i (by omega)])
    (fun i h1 h2 => hgap i h1 (by omega))
    (fun i h1 _ => by rw [href_evol]; unfold flip1; simp [show i ≠ A by omega])
    href_lock

/-- Screened single-cell cone (odd anchor): for any whole-line configuration `x` (arbitrary right
tail allowed), if `evol x 11` is `cb` left of `A`, `!cb A` at `A`, and `cb` on `[A + 1, A + 35]`,
then `Lock x (A - 23)`. -/
theorem screened_single_cell_odd_locked (A : Int) (hA : A % 2 = 1) (x : Int → Bool)
    (hleft : ∀ i, i < A → evol x 11 i = cb i)
    (hflip : evol x 11 A = !cb A)
    (hgap : ∀ i, A < i → i ≤ A + 35 → evol x 11 i = cb i) :
    Lock x (A - 23) := by
  let d : Int := 1 - A
  have hd : d % 2 = 0 := by omega
  let ref := shiftCfg d (iterPred (flip1 1) 1 11)
  have href_evol : evol ref 11 = flip1 A := by
    funext i
    rw [evol_shift d, evol_iterPred (flip1 1) 1 (fun j hj => by unfold flip1; simp [show j ≠ 1 by omega]) 11]
    have hsh := congrFun (flip1_shift 1 d hd) i
    have hA' : 1 - d = A := by omega
    simpa [shiftCfg, hA'] using hsh
  have href_lock : Lock ref (A - 23) := by
    have h := lock_shift (d := d) hd flip1_1_iterPred_lock11
    rwa [show (-22 : Int) - d = A - 23 by omega] at h
  exact evol_lock_of_screened_cluster 11 x ref A (A - 23) (by omega)
    (fun i hi => by
      rw [href_evol]; unfold flip1
      by_cases hEq : i = A
      · subst hEq; simp [hflip]
      · simp [hEq, hleft i (by omega)])
    (fun i h1 h2 => hgap i h1 (by omega))
    (fun i h1 _ => by rw [href_evol]; unfold flip1; simp [show i ≠ A by omega])
    href_lock

/-- Build right-to-left planes for the `M` two-cell configurations `flip2 A (A + j + 1)`
(`0 ≤ j < M`), supported on `[A, A + M]`. -/
def initTwoCellAux (ones : Nat) : Nat → Nat → Bool → List Nat → List Nat
  | 0, _, _, acc => acc
  | rem + 1, k, pk, acc =>
    let diff := if k = 0 then ones else (1 <<< (k - 1))
    initTwoCellAux ones rem (k + 1) (!pk) ((diff ^^^ cbP ones pk) :: acc)

def initTwoCellPlanes (M : Nat) (pA : Bool) : List Nat :=
  initTwoCellAux (allOnes M) (M + 1) 0 pA []

private theorem initTwoCellAux_spec (M : Nat) (A : Int) :
    ∀ (rem k : Nat) (acc : List Nat),
      acc.length = k →
      (∀ j, j < M → ∀ r (hr : r < acc.length),
        acc[r].testBit j = flip2 A (A + (j : Int) + 1) (A + ((k - 1 - r : Nat) : Int))) →
      (initTwoCellAux (allOnes M) rem k (cb (A + (k : Int))) acc).length = k + rem ∧
      ∀ j, j < M → ∀ r (hr : r < (initTwoCellAux (allOnes M) rem k (cb (A + (k : Int))) acc).length),
        (initTwoCellAux (allOnes M) rem k (cb (A + (k : Int))) acc)[r].testBit j =
          flip2 A (A + (j : Int) + 1) (A + ((k + rem - 1 - r : Nat) : Int))
  | 0, k, acc, hlen, hacc => by
    simp only [initTwoCellAux, Nat.add_zero]
    exact ⟨hlen, hacc⟩
  | rem + 1, k, acc, hlen, hacc => by
    simp only [initTwoCellAux]
    have hcb1 : (!cb (A + (k : Int))) = cb (A + ((k + 1 : Nat) : Int)) := by
      rw [show A + ((k + 1 : Nat) : Int) = A + (k : Int) + 1 by omega, cb_add_one]
    let diff := if k = 0 then allOnes M else (1 <<< (k - 1))
    have hacc' : ∀ j, j < M → ∀ r (hr : r < ((diff ^^^ cbP (allOnes M) (cb (A + (k : Int)))) :: acc).length),
        ((diff ^^^ cbP (allOnes M) (cb (A + (k : Int)))) :: acc)[r].testBit j =
          flip2 A (A + (j : Int) + 1) (A + ((k + 1 - 1 - r : Nat) : Int)) := by
      intro j hj r hr
      cases r with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.add_sub_cancel, Nat.sub_zero,
          Nat.testBit_xor, testBit_cbP hj]
        unfold flip2
        by_cases hk0 : k = 0
        · subst hk0
          simp only [diff, ↓reduceIte, testBit_allOnes, hj, decide_true, Int.natCast_zero,
            Int.add_zero, true_or]
          cases cb A <;> rfl
        · simp only [diff, hk0, ↓reduceIte, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
          by_cases hkj : k - 1 = j
          · have heq : A + (k : Int) = A + (j : Int) + 1 := by omega
            simp only [hkj, decide_true, heq, or_true, ↓reduceIte]
            cases cb (A + (j : Int) + 1) <;> rfl
          · have hne1 : A + (k : Int) ≠ A := by omega
            have hne2 : A + (k : Int) ≠ A + (j : Int) + 1 := by omega
            simp only [hkj, decide_false, hne1, hne2, or_self, ↓reduceIte]
            cases cb (A + (k : Int)) <;> rfl
      | succ r =>
        simp only [List.getElem_cons_succ]
        rw [show k + 1 - 1 - (r + 1) = k - 1 - r by omega]
        exact hacc j hj r (by simpa using hr)
    have hih := initTwoCellAux_spec M A rem (k + 1)
      ((diff ^^^ cbP (allOnes M) (cb (A + (k : Int)))) :: acc) (by simp [hlen]) hacc'
    simp only [hcb1]
    refine ⟨by rw [hih.1]; omega, fun j hj r hr => ?_⟩
    have := hih.2 j hj r hr
    rwa [show k + 1 + rem = k + (rem + 1) by omega] at this

private theorem initTwoCellPlanes_ok (M : Nat) (A : Int) :
    (initTwoCellPlanes M (cb A)).length = M + 1 ∧
    PlanesOk M (fun j => flip2 A (A + (j : Int) + 1)) (A + (M : Int)) (initTwoCellPlanes M (cb A)) := by
  have hspec := initTwoCellAux_spec M A (M + 1) 0 [] rfl (fun _ _ _ hr => by simp at hr)
  have hlen : (initTwoCellPlanes M (cb A)).length = M + 1 := by
    simpa [initTwoCellPlanes, Int.natCast_zero, Int.add_zero] using hspec.1
  refine ⟨hlen, ?_, ?_, ?_⟩
  · intro j hj i hi
    unfold flip2; simp [show ¬ (i = A ∨ i = A + (j : Int) + 1) by omega]
  · intro j hj i hi
    rw [hlen] at hi
    unfold flip2; simp [show ¬ (i = A ∨ i = A + (j : Int) + 1) by omega]
  · intro j hj k hk
    have hbit := hspec.2 j hj k (by simpa [initTwoCellPlanes, Int.natCast_zero, Int.add_zero] using hk)
    rw [hlen] at hk
    have hpos : A + ((M - k : Nat) : Int) = A + (M : Int) - (k : Int) := by omega
    simpa [initTwoCellPlanes, Int.natCast_zero, Int.add_zero, hpos] using hbit

private theorem check_twoCell_even_32 :
    let ones := allOnes 32
    let ps0 := initTwoCellPlanes 32 (cb 0)
    let res := iterStep ones 18 (cb 32) ps0
    let diffs := rtlToLtrDiffs ones res.1 res.2 []
    let pLmin := cb ((32 : Int) - (18 : Int) - ((33 + 3 * 18 : Nat) : Int) + 1)
    scanLock ones 100 0 pLmin ones 0 diffs == ones := by decide +kernel

private theorem check_twoCell_odd_35 :
    let ones := allOnes 35
    let ps0 := initTwoCellPlanes 35 (cb 1)
    let res := iterStep ones 19 (cb 36) ps0
    let diffs := rtlToLtrDiffs ones res.1 res.2 []
    let pLmin := cb ((36 : Int) - (19 : Int) - ((36 + 3 * 19 : Nat) : Int) + 1)
    scanLock ones 120 0 pLmin ones 0 diffs == ones := by decide +kernel

private theorem twoCell_near_even_lock (j : Nat) (hj : j < 32) :
    ∃ L, Lock (iterPred (flip2 0 ((j : Int) + 1)) 32 18) L := by
  have hok := initTwoCellPlanes_ok 32 0
  have h := bitSliced_lock_sound 32 18 100 (fun k => flip2 0 (0 + (k : Int) + 1)) 32
    (initTwoCellPlanes 32 (cb 0)) (by simpa using hok.2) (by simpa [hok.1] using check_twoCell_even_32) j hj
  obtain ⟨L, hL, _⟩ := h
  exact ⟨L, by simpa using hL⟩

private theorem twoCell_near_odd_lock (j : Nat) (hj : j < 35) :
    ∃ L, Lock (iterPred (flip2 1 (1 + (j : Int) + 1)) 36 19) L := by
  have hok := initTwoCellPlanes_ok 35 1
  have h := bitSliced_lock_sound 35 19 120 (fun k => flip2 1 (1 + (k : Int) + 1)) 36
    (initTwoCellPlanes 35 (cb 1)) (by simpa using hok.2) (by simpa [hok.1] using check_twoCell_odd_35) j hj
  obtain ⟨L, hL, _⟩ := h
  exact ⟨L, by simpa using hL⟩

/-- Universal two-cell lock entry (no width bound): for every `A < B`, every `t`-step preimage
(`t ≥ 19`) of `flip2 A B` is locked. -/
theorem two_cell_preimage_locked_ge_19 (A B : Int) (hAB : A < B) (t : Nat) (ht : 19 ≤ t)
    (x : Int → Bool) (hevol : evol x t = flip2 A B) :
    ∃ L, Lock x L := by
  have hpar : A % 2 = 0 ∨ A % 2 = 1 := by omega
  rcases hpar with hA | hA
  · by_cases hfar : A + 33 ≤ B
    · let x10 := evol x (t - 10)
      have he10 : evol x10 10 = flip2 A B := by
        have := evol_add x (t - 10) 10
        rw [show t - 10 + 10 = t by omega, hevol] at this
        exact this.symm
      have hlock10 : Lock x10 (A - 22) :=
        screened_single_cell_even_locked A hA x10
          (fun i hi => by rw [he10]; unfold flip2; simp [show ¬ (i = A ∨ i = B) by omega])
          (by rw [he10]; unfold flip2; simp)
          (fun i h1 h2 => by rw [he10]; unfold flip2; simp [show ¬ (i = A ∨ i = B) by omega])
      exact ⟨A - 22 - 4 * ((t - 10 : Nat) : Int), lock_run x (t - 10) (A - 22) hlock10⟩
    · let j : Nat := (B - A - 1).toNat
      have hj : j < 32 := by omega
      obtain ⟨L0, hL0⟩ := twoCell_near_even_lock j hj
      let x18 := evol x (t - 18)
      have he18 : evol x18 18 = flip2 A B := by
        have := evol_add x (t - 18) 18
        rw [show t - 18 + 18 = t by omega, hevol] at this
        exact this.symm
      let ref := shiftCfg (-A) (iterPred (flip2 0 ((j : Int) + 1)) 32 18)
      have href_evol : evol ref 18 = flip2 A B := by
        funext i
        rw [evol_shift (-A), evol_iterPred (flip2 0 ((j : Int) + 1)) 32
          (fun k hk => by unfold flip2; simp [show ¬ (k = 0 ∨ k = (j : Int) + 1) by omega]) 18]
        have hsh := congrFun (flip2_shift 0 ((j : Int) + 1) (-A) (by omega)) i
        have hB_eq : (j : Int) + 1 - -A = B := by omega
        simpa [shiftCfg, hB_eq] using hsh
      have hx18_eq : x18 = ref :=
        evol_unique_of_cb_right 18 x18 ref B (by rw [he18, href_evol])
          (fun i hi => by rw [he18]; unfold flip2; simp [show ¬ (i = A ∨ i = B) by omega])
      have hlock18 : Lock x18 (L0 - -A) := by
        rw [hx18_eq]
        exact lock_shift (d := -A) (by omega) hL0
      exact ⟨L0 - -A - 4 * ((t - 18 : Nat) : Int), lock_run x (t - 18) (L0 - -A) hlock18⟩
  · by_cases hfar : A + 36 ≤ B
    · let x11 := evol x (t - 11)
      have he11 : evol x11 11 = flip2 A B := by
        have := evol_add x (t - 11) 11
        rw [show t - 11 + 11 = t by omega, hevol] at this
        exact this.symm
      have hlock11 : Lock x11 (A - 23) :=
        screened_single_cell_odd_locked A hA x11
          (fun i hi => by rw [he11]; unfold flip2; simp [show ¬ (i = A ∨ i = B) by omega])
          (by rw [he11]; unfold flip2; simp)
          (fun i h1 h2 => by rw [he11]; unfold flip2; simp [show ¬ (i = A ∨ i = B) by omega])
      exact ⟨A - 23 - 4 * ((t - 11 : Nat) : Int), lock_run x (t - 11) (A - 23) hlock11⟩
    · let j : Nat := (B - A - 1).toNat
      have hj : j < 35 := by omega
      obtain ⟨L0, hL0⟩ := twoCell_near_odd_lock j hj
      let x19 := evol x (t - 19)
      have he19 : evol x19 19 = flip2 A B := by
        have := evol_add x (t - 19) 19
        rw [show t - 19 + 19 = t by omega, hevol] at this
        exact this.symm
      let d : Int := 1 - A
      have hd : d % 2 = 0 := by omega
      let ref := shiftCfg d (iterPred (flip2 1 (1 + (j : Int) + 1)) 36 19)
      have href_evol : evol ref 19 = flip2 A B := by
        funext i
        rw [evol_shift d, evol_iterPred (flip2 1 (1 + (j : Int) + 1)) 36
          (fun k hk => by unfold flip2; simp [show ¬ (k = 1 ∨ k = 1 + (j : Int) + 1) by omega]) 19]
        have hsh := congrFun (flip2_shift 1 (1 + (j : Int) + 1) d hd) i
        have hA_eq : 1 - d = A := by omega
        have hB_eq : 1 + (j : Int) + 1 - d = B := by omega
        simpa [shiftCfg, hA_eq, hB_eq] using hsh
      have hx19_eq : x19 = ref :=
        evol_unique_of_cb_right 19 x19 ref B (by rw [he19, href_evol])
          (fun i hi => by rw [he19]; unfold flip2; simp [show ¬ (i = A ∨ i = B) by omega])
      have hlock19 : Lock x19 (L0 - d) := by
        rw [hx19_eq]
        exact lock_shift (d := d) hd hL0
      exact ⟨L0 - d - 4 * ((t - 19 : Nat) : Int), lock_run x (t - 19) (L0 - d) hlock19⟩

/-- Existence of a locked 19-step preimage for every two-cell perturbation `flip2 A B` (`A < B`). -/
theorem two_cell_perturbation_enters_lock (A B : Int) (hAB : A < B) :
    ∃ x L, evol x 19 = flip2 A B ∧ Lock x L := by
  let x := iterPred (flip2 A B) B 19
  have he : evol x 19 = flip2 A B :=
    evol_iterPred (flip2 A B) B (fun i hi => by unfold flip2; simp [show ¬ (i = A ∨ i = B) by omega]) 19
  obtain ⟨L, hL⟩ := two_cell_preimage_locked_ge_19 A B hAB 19 (Nat.le_refl 19) x he
  exact ⟨x, L, he, hL⟩

/-- If `evol x t` is `cb` strictly right of `B` and `Lock x L`, then `L + t + 9 ≤ B`. -/
theorem lock_pos_le_of_cb_right (t : Nat) (x : Int → Bool) (B L : Int)
    (hcb : ∀ i, B < i → evol x t i = cb i) (hlock : Lock x L) :
    L + (t : Int) + 9 ≤ B := by
  have hx : x = iterPred (evol x t) B t :=
    evol_unique_of_cb_right t x (iterPred (evol x t) B t) B
      (evol_iterPred (evol x t) B hcb t).symm hcb
  obtain ⟨a, _, _, hword⟩ := hlock
  have h9 : x (L + 9) = xor (cb (L + 9)) (letter a 9) := hword 9 (by omega)
  have hdiff : x (L + 9) ≠ cb (L + 9) := by
    rw [h9]; cases a <;> cases cb (L + 9) <;> decide
  by_cases hle : L + (t : Int) + 9 ≤ B
  · exact hle
  · exfalso
    have hclean : x (L + 9) = cb (L + 9) := by
      rw [hx]; exact iterPred_right (evol x t) B hcb t (L + 9) (by omega)
    exact hdiff hclean

private def flip2_1_13_planes : List Nat :=
  [0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0]

private theorem flip2_1_13_planesOk :
    PlanesOk 1 (fun _ => flip2 1 13) 13 flip2_1_13_planes := by
  refine ⟨fun j hj i hi => ?_, fun j hj i hi => ?_, fun j hj k hk => ?_⟩
  · unfold flip2; simp [show ¬ (i = 1 ∨ i = 13) by omega]
  · simp only [flip2_1_13_planes, List.length_cons, List.length_nil] at hi
    unfold flip2; simp [show ¬ (i = 1 ∨ i = 13) by omega]
  · have hj0 : j = 0 := by omega
    subst hj0
    simp only [flip2_1_13_planes, List.length_cons, List.length_nil] at hk
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
      simp [flip2_1_13_planes, flip2, cb]
    | k + 13 => omega

private theorem check_flip2_1_13_notLock18 :
    let res := iterStep (allOnes 1) 18 (cb 13) flip2_1_13_planes
    let diffs := rtlToLtrDiffs (allOnes 1) res.1 res.2 []
    let pPos := cb ((13 : Int) - (18 : Int) - ((13 + 3 * 18 : Nat) : Int) + 1 + (37 : Int))
    checkNotLocked1 37 pPos diffs = true := by decide +kernel

/-- Sharpness of the 19-step two-cell lock entry bound: the unique 18-step preimage of
`flip2 1 13` is not locked at any position. -/
theorem two_cell_not_locked_at_18 (x : Int → Bool) (hevol : evol x 18 = flip2 1 13) :
    ¬ ∃ L, Lock x L := by
  have huniq : x = iterPred (flip2 1 13) 13 18 :=
    evol_unique_of_cb_right 18 x (iterPred (flip2 1 13) 13 18) 13
      (by rw [hevol, evol_iterPred (flip2 1 13) 13
        (fun i hi => by unfold flip2; simp [show ¬ (i = 1 ∨ i = 13) by omega]) 18])
      (fun i hi => by rw [hevol]; unfold flip2; simp [show ¬ (i = 1 ∨ i = 13) by omega])
  rw [huniq]
  exact singleLane_notLocked_sound 18 37 (flip2 1 13) 13 flip2_1_13_planes
    flip2_1_13_planesOk check_flip2_1_13_notLock18

/-- Perturbation of `cb` flipping every position in `ps`. -/
def flipList (ps : List Int) (i : Int) : Bool := if i ∈ ps then !cb i else cb i

end Rule30CheckerboardPerturbationCones

/-!
# How fast the checkerboard can advance

A row that is the checkerboard to the left has a front: the first pair of cells, counted from an
even cell, that is not white, black. One tick moves the front 0, 2 or 4 cells to the right, whatever
stands there. `Rule30CheckerboardLock` describes the locked fronts, which have moved four cells at
every tick of their past. This module bounds all others.

* `unlocked_front`: a front that is not locked stays so, and moves at most `2 t + 4` cells in `t`
  ticks.
* `two_speeds`: so a front is locked for ever and moves four cells a tick, or it is locked for `s`
  ticks and then moves at most `2 t + 4` cells in any `t` ticks.
* `lock_of_cleared`: `2 t + 6` clean cells after `t` ticks show that the front was locked at the
  start. For `t = 3` this is the three-step theorem of `Rule30CheckerboardDynamics`.
* `attained`: one finite change of the checkerboard is at `2 t + 4` at `t = 2, 6, 10, …, 42`.
* `beside_black`: the same bound to the right of a column, as long as the column stays black.

`Rule30WallPotential` bounds the speed from below, by 13/54 of a cell a tick on average.

The proof is a credit on three words. A front moves four cells exactly when its row begins `10001`.
Two such moves in a row need a locked word or `1000111011`, and a front that rests and then shows
`1000111011` stood on `0000010001`. The credit is 4 on `1000111011`, 2 on every other word that
begins `10001`, 2 on `0000010001` and 0 on the rest. What a tick gains over two cells is taken from
the credit.
-/

namespace Rule30CheckerboardFronts

open Rule30Jen (rule)
open Rule30Realization (evol)
open Rule30CheckerboardLock

/-! ### Fronts -/

/-- The row `y` is the checkerboard left of the even cell `q`, and not on the pair `q, q + 1`. -/
def FrontAt (y : Int → Bool) (q : Int) : Prop :=
  q % 2 = 0 ∧ (∀ i, i < q → y i = cb i) ∧ ¬ (y q = false ∧ y (q + 1) = true)

private theorem cb_even {q : Int} (h : q % 2 = 0) : cb q = false := by simp [cb, h]
private theorem cb_odd {q : Int} (h : q % 2 = 1) : cb q = true := by simp [cb, h]

/-- A row has at most one front. -/
theorem front_unique {y : Int → Bool} {p q : Int} (f : FrontAt y p) (g : FrontAt y q) : p = q := by
  have no : ∀ {p q : Int}, FrontAt y p → FrontAt y q → ¬ p < q := by
    intro p q f g lt
    have := f.1
    have := g.1
    exact f.2.2 ⟨by rw [g.2.1 _ lt, cb_even f.1], by rw [g.2.1 _ (by omega), cb_odd (by omega)]⟩
  have := no f g
  have := no g f
  omega

private theorem clean_two {y : Int → Bool} {q : Int} (ev : q % 2 = 0) (left : ∀ i, i < q → y i = cb i)
    (h : y q = false ∧ y (q + 1) = true) : ∀ i, i < q + 2 → y i = cb i := by
  intro i hi
  obtain lt | rfl | rfl : i < q ∨ i = q ∨ i = q + 1 := by omega
  · exact left i lt
  · rw [h.1, cb_even ev]
  · rw [h.2, cb_odd (by omega)]

/-- A row that is the checkerboard far to the left and differs from it at `i` has a front at or
before `i`. -/
theorem front_exists {y : Int → Bool} {a i : Int} (left : ∀ j, j < a → y j = cb j)
    (h : y i ≠ cb i) : ∃ p, p ≤ i ∧ FrontAt y p := by
  have key : ∀ n : Nat, ∀ a : Int, a % 2 = 0 → i < a + 2 * n → (∀ j, j < a → y j = cb j) →
      ∃ p, p ≤ i ∧ FrontAt y p := by
    intro n
    induction n with
    | zero => intro a _ b l; exact absurd (l i (by omega)) h
    | succ n ih =>
      intro a e b l
      by_cases c : y a = false ∧ y (a + 1) = true
      · exact ih (a + 2) (by omega) (by omega) (clean_two e l c)
      · exact ⟨a, Int.not_lt.mp fun lt => h (l i lt), e, l, c⟩
  exact key ((i - (a - a % 2)).toNat + 1) (a - a % 2) (by omega) (by omega)
    (fun j hj => left j (by omega))

/-- One of the two cells at a front is off the checkerboard. -/
theorem front_off {y : Int → Bool} {q : Int} (f : FrontAt y q) :
    ∃ i, q ≤ i ∧ i < q + 2 ∧ y i ≠ cb i := by
  by_cases a : y q = cb q
  · refine ⟨q + 1, by omega, by omega, fun e => f.2.2 ⟨by rw [a, cb_even f.1], ?_⟩⟩
    rw [e, cb_odd (by have := f.1; omega)]
  · exact ⟨q, by omega, by omega, a⟩

/-- A lock stands at the front. -/
theorem front_of_lock {y : Int → Bool} {L : Int} (l : Lock y L) : FrontAt y L := by
  obtain ⟨clean, off⟩ := lock_front l
  have ev := l.choose_spec.1
  exact ⟨ev, clean, fun n => by rw [n.1, cb_even ev] at off; cases off⟩

/-! ### One tick -/

/-- Four for `1000111011`, two for any other word beginning `10001`, two for `0000010001`, nothing
otherwise. -/
private def word (a b c d e f g h i j : Bool) : Nat :=
  if a && !b && !c && !d && e then (if f && g && !h && i && j then 4 else 2)
  else if !a && !b && !c && !d && !e && f && !g && !h && !i && j then 2 else 0

/-- What a front may still gain on two cells a tick. -/
private def credit (y : Int → Bool) (q : Int) : Nat :=
  word (y q) (y (q + 1)) (y (q + 2)) (y (q + 3)) (y (q + 4)) (y (q + 5)) (y (q + 6)) (y (q + 7))
    (y (q + 8)) (y (q + 9))

private theorem credit_le (y : Int → Bool) (q : Int) : credit y q ≤ 4 := by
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

/-- The ten letters of the lock, in raw cells `1000111` `!i` `i` `0`. -/
private theorem lock_iff {y : Int → Bool} {q : Int} (f : FrontAt y q) :
    Lock y q ↔ (y q = true ∧ y (q + 1) = false ∧ y (q + 2) = false ∧ y (q + 3) = false ∧
      y (q + 4) = true) ∧ y (q + 5) = true ∧ y (q + 6) = true ∧ y (q + 7) = !y (q + 8) ∧
      y (q + 9) = false := by
  constructor
  · rintro ⟨a, -, -, w⟩
    have w : ∀ k : Nat, k < 10 → y (q + k) = xor (cb k) (letter a k) := fun k hk => by
      rw [w k hk, cb_even_add q f.1]
    have := And.intro (w 0 (by omega)) (And.intro (w 1 (by omega)) (And.intro (w 2 (by omega))
      (And.intro (w 3 (by omega)) (And.intro (w 4 (by omega)) (And.intro (w 5 (by omega))
      (And.intro (w 6 (by omega)) (And.intro (w 7 (by omega)) (And.intro (w 8 (by omega))
      (w 9 (by omega))))))))))
    cases a <;> simp [cb, letter] at this <;> simp [this]
  · rintro ⟨⟨a, b, c, d, e⟩, g, h, i, j⟩
    refine ⟨y (q + 8), f.1, f.2.1, ?_⟩
    intro k hk
    rw [cb_even_add q f.1]
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
    all_goals simp [cb, letter, *]

/-- One tick. A front moves 0, 2 or 4 cells, and 4 if it is locked. An unlocked front stays
unlocked, and what it gains on two cells is taken from its credit. -/
private theorem front_step {y z : Int → Bool} (h : PreAll y z) {q : Int} (f : FrontAt y q) :
    ∃ j : Nat, FrontAt z (q + j) ∧ (Lock y q → j = 4) ∧
      (¬ Lock y q → ¬ Lock z (q + j) ∧ credit z (q + j) + j ≤ credit y q + 2) := by
  have still : ∀ j : Nat, FrontAt z (q + j) → ¬ Lock y q → ¬ Lock z (q + j) := by
    intro j _ un l
    have b := lock_pre y z _ (h.pre _) l
    exact un (front_unique (front_of_lock b) f ▸ b)
  have raw := lock_iff f
  obtain ⟨ev, left, mis⟩ := f
  have black : y (q - 1) = true := by rw [left _ (by omega), cb_odd (by omega)]
  have clean : ∀ i, i < q → z i = cb i := by
    intro i hi
    by_cases e : i = q - 1
    · subst e
      rw [h, black, left _ (by omega), cb_even (by omega), cb_odd (by omega)]
      simp [rule]
    · rw [h, left _ (by omega), left _ (by omega), left _ (by omega), cb_fixed]
  have c0 : z q = rule true (y q) (y (q + 1)) := by rw [h, black]
  have c : ∀ k : Int, z (q + k) = rule (y (q + (k - 1))) (y (q + k)) (y (q + (k + 1))) := by
    intro k
    rw [h, show q + k - 1 = q + (k - 1) by omega, show q + k + 1 = q + (k + 1) by omega]
  have c1 := c 1
  have c2 := c 2
  have c3 := c 3
  have c4 := c 4
  have c5 := c 5
  have c6 := c 6
  have c7 := c 7
  have c8 := c 8
  have c9 := c 9
  have c10 := c 10
  have c11 := c 11
  have c12 := c 12
  have c13 := c 13
  simp only [Int.reduceSub, Int.reduceAdd, Int.add_zero]
    at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13
  by_cases r0 : z q = false ∧ z (q + 1) = true
  · obtain ⟨ya, yb, yc⟩ := opens _ _ _ mis (c0 ▸ r0.1) (c1 ▸ r0.2)
    rw [yb, yc] at c2
    rw [yc] at c3
    by_cases r2 : z (q + 2) = false ∧ z (q + 3) = true
    · obtain ⟨yd, ye⟩ := opens_more _ _ (c2 ▸ r2.1) (c3 ▸ r2.2)
      have fz : FrontAt z (q + (4 : Nat)) := by
        refine ⟨by omega, ?_, ?_⟩
        · have := clean_two (by omega) (clean_two ev clean r0)
            (by rwa [Int.add_assoc, show (2 : Int) + 1 = 3 from rfl])
          rwa [Int.add_assoc] at this
        · rw [show q + ((4 : Nat) : Int) = q + 4 by omega, c4, yd, ye]
          simp [rule]
      refine ⟨4, fz, fun _ => rfl, fun un => ⟨still 4 fz un, ?_⟩⟩
      have := four _ _ _ _ _ (y (q + 10)) (y (q + 11)) (y (q + 12)) (y (q + 13)) (y (q + 14))
        fun n => un (raw.mpr ⟨⟨ya, yb, yc, yd, ye⟩, n⟩)
      simp only [credit, Int.cast_ofNat_Int, Int.add_assoc, Int.reduceAdd]
      rw [c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, ya, yb, yc, yd, ye]
      omega
    · have fz : FrontAt z (q + (2 : Nat)) := by
        refine ⟨by omega, clean_two ev clean r0, ?_⟩
        rwa [show q + ((2 : Nat) : Int) = q + 2 by omega, Int.add_assoc]
      rw [c2, c3] at r2
      refine ⟨2, fz, fun l => absurd ?_ r2, fun un => ⟨still 2 fz un, ?_⟩⟩
      · obtain ⟨⟨-, -, -, d, e⟩, -⟩ := raw.mp l
        rw [d, e]; decide
      have := two _ _ (y (q + 5)) (y (q + 6)) (y (q + 7)) (y (q + 8)) (y (q + 9)) (y (q + 10))
        (y (q + 11)) (y (q + 12)) r2
      simp only [credit, Int.cast_ofNat_Int, Int.add_assoc, Int.reduceAdd]
      rw [c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, ya, yb, yc]
      omega
  · have fz : FrontAt z (q + (0 : Nat)) := by
      rw [show q + ((0 : Nat) : Int) = q by omega]
      exact ⟨ev, clean, r0⟩
    rw [c0, c1] at r0
    refine ⟨0, fz, fun l => absurd ?_ r0, fun un => ⟨still 0 fz un, ?_⟩⟩
    · obtain ⟨⟨a, b, c, -, -⟩, -⟩ := raw.mp l
      rw [a, b, c]; decide
    have := rest _ _ _ (y (q + 3)) (y (q + 4)) (y (q + 5)) (y (q + 6)) (y (q + 7)) (y (q + 8))
      (y (q + 9)) (y (q + 10)) mis r0
    rw [show q + ((0 : Nat) : Int) = q by omega]
    simp only [credit]
    rw [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9]
    omega

/-! ### Any number of ticks -/

private theorem run_from (x : Int → Bool) {p : Int} (s : Nat) (f : FrontAt (evol x s) p)
    (un : ¬ Lock (evol x s) p) (t : Nat) : ∃ n : Nat, FrontAt (evol x (s + t)) (p + n) ∧
      ¬ Lock (evol x (s + t)) (p + n) ∧
      n + credit (evol x (s + t)) (p + n) ≤ 2 * t + credit (evol x s) p := by
  induction t with
  | zero => exact ⟨0, by simpa using f, by simpa using un, by simp⟩
  | succ t ih =>
    obtain ⟨n, fn, un, le⟩ := ih
    obtain ⟨j, fj, -, go⟩ := front_step (preAll_evol x (s + t)) fn
    obtain ⟨uj, lj⟩ := go un
    refine ⟨n + j, ?_⟩
    rw [show p + ((n + j : Nat) : Int) = p + n + j by omega]
    refine ⟨fj, uj, ?_⟩
    show n + j + credit (evol x (s + t + 1)) (p + n + j) ≤ _
    omega

/-- The speed gap. A front that is not locked at the start is never locked later, and in `t` ticks
it moves at most `2 t + 4` cells, whatever stands to the right. -/
theorem unlocked_front (x : Int → Bool) {p : Int} (f : FrontAt x p) (un : ¬ Lock x p) (t : Nat) :
    ∃ n : Nat, n ≤ 2 * t + 4 ∧ FrontAt (evol x t) (p + n) ∧ ¬ Lock (evol x t) (p + n) := by
  obtain ⟨n, fn, un, le⟩ := run_from x 0 f un t
  rw [Nat.zero_add] at fn un
  have := credit_le (evol x 0) p
  exact ⟨n, by omega, fn, un⟩

/-- Four or two. Either the front at `p` is locked at every tick and moves four cells at each, or
it is locked for `s` ticks, at tick `s` it is not, and from there it moves at most `2 t + 4` cells in
any `t` ticks. -/
theorem two_speeds (x : Int → Bool) {p : Int} (f : FrontAt x p) :
    (∀ t : Nat, Lock (evol x t) (p + 4 * t)) ∨
    ∃ s : Nat, (∀ t : Nat, t < s → Lock (evol x t) (p + 4 * t)) ∧
      ∀ t : Nat, ∃ n : Nat, n ≤ 2 * t + 4 ∧ FrontAt (evol x (s + t)) (p + 4 * s + n) := by
  by_cases ex : ∃ s : Nat, (∀ t : Nat, t < s → Lock (evol x t) (p + 4 * t)) ∧
      ¬ Lock (evol x s) (p + 4 * s)
  · obtain ⟨s, before, un⟩ := ex
    refine Or.inr ⟨s, before, fun t => ?_⟩
    have fs : FrontAt (evol x s) (p + 4 * s) := by
      cases s with
      | zero => rw [show p + 4 * ((0 : Nat) : Int) = p by omega]; exact f
      | succ s =>
        have l := before s (by omega)
        obtain ⟨j, g, four, -⟩ := front_step (preAll_evol x s) (front_of_lock l)
        rw [four l] at g
        rwa [show p + 4 * ((s + 1 : Nat) : Int) = p + 4 * s + (4 : Nat) by omega]
    obtain ⟨n, g, -, le⟩ := run_from x s fs un t
    have := credit_le (evol x s) (p + 4 * s)
    exact ⟨n, by omega, g⟩
  · refine Or.inl fun t => ?_
    induction t using Nat.strongRecOn with
    | ind t ih => exact Classical.byContradiction fun n => ex ⟨t, ih, n⟩

/-- Fast means locked. If a front at `p` has cleared `2 t + 6` cells after `t` ticks, it was locked
at the start. -/
theorem lock_of_cleared (x : Int → Bool) {p : Int} (f : FrontAt x p) (t : Nat)
    (clear : ∀ i, p ≤ i → i < p + 2 * t + 6 → evol x t i = cb i) : Lock x p := by
  refine Classical.byContradiction fun un => ?_
  obtain ⟨n, le, g, -⟩ := unlocked_front x f un t
  obtain ⟨i, l, r, off⟩ := front_off g
  exact off (clear i (by omega) (by omega))

/-- Beside a black column. Let the odd column `c` be black at the ticks before `t`. Put the
checkerboard in place of everything up to `c`, and let that row have an unlocked front at `p > c`.
Then `x` itself shows a cell that is not on the checkerboard among the first `2 t + 6` from `p`. -/
theorem beside_black (x : Int → Bool) {c p : Int} (odd : c % 2 = 1) (t : Nat)
    (black : ∀ s, s < t → evol x s c = true) (lt : c < p)
    (f : FrontAt (fun i => if i ≤ c then cb i else x i) p)
    (un : ¬ Lock (fun i => if i ≤ c then cb i else x i) p) :
    ∃ i, p ≤ i ∧ i < p + 2 * t + 6 ∧ evol x t i ≠ cb i := by
  generalize e : (fun i => if i ≤ c then cb i else x i) = y at f un
  have same : ∀ s, s ≤ t → ∀ i, c < i → evol x s i = evol y s i := by
    intro s
    induction s with
    | zero => intro _ i hi; simp [evol, ← e, show ¬ i ≤ c by omega]
    | succ s ih =>
      intro le i hi
      have all : ∀ j, c ≤ j → evol x s j = evol y s j := by
        intro j hj
        by_cases wall : j = c
        · obtain ⟨n, -, g, -⟩ := unlocked_front y f un s
          rw [wall, black s (by omega), g.2.1 c (by omega), cb_odd odd]
        · exact ih (by omega) j (by omega)
      rw [evol, evol, all _ (by omega), all _ (by omega), all _ (by omega)]
  obtain ⟨n, le, g, -⟩ := unlocked_front y f un t
  obtain ⟨i, l, r, off⟩ := front_off g
  exact ⟨i, by omega, by omega, by rwa [same t (Nat.le_refl t) i (by omega)]⟩

/-! ### The bound is attained -/

/-- The checkerboard, changed at the cells `2 j` where `u` has a binary digit 1 at `j`, and at the
cells `2 j + 1` where `v` has one. -/
private def changed (u v : Nat) (i : Int) : Bool :=
  if i < 0 then cb i
  else if i % 2 = 0 then u.testBit (i / 2).toNat else !v.testBit (i / 2).toNat

private def tick (s : Nat × Nat) : Nat × Nat :=
  (s.2 <<< 1 ^^^ s.2 ^^^ (s.1 &&& s.2), s.1 ^^^ s.2 ^^^ (s.1 >>> 1 &&& s.2))

private theorem changed_even (u v j : Nat) : changed u v (2 * j) = u.testBit j := by
  simp [changed, show ¬ (2 * (j : Int) < 0) by omega, show 2 * (j : Int) / 2 = j by omega]

private theorem changed_odd (u v j : Nat) : changed u v (2 * j + 1) = !v.testBit j := by
  simp [changed, show ¬ (2 * (j : Int) + 1 < 0) by omega,
    show (2 * (j : Int) + 1) / 2 = j by omega, show (2 * (j : Int) + 1) % 2 = 1 by omega]

private theorem changed_left (u v : Nat) {i : Int} (h : i < 0) : changed u v i = cb i := by
  simp [changed, h]

private theorem evol_changed (s : Nat × Nat) :
    ∀ t, evol (changed s.1 s.2) t = changed (Nat.repeat tick t s).1 (Nat.repeat tick t s).2
  | 0 => rfl
  | t + 1 => by
    funext i
    rw [evol, evol_changed s t, Nat.repeat]
    generalize Nat.repeat tick t s = w
    obtain ⟨u, v⟩ := w
    obtain lt | ⟨j, rfl⟩ | ⟨j, rfl⟩ :
        i < 0 ∨ (∃ j : Nat, i = 2 * j) ∨ ∃ j : Nat, i = 2 * j + 1 := by
      by_cases lt : i < 0
      · exact Or.inl lt
      · by_cases e : i % 2 = 0
        · exact Or.inr (Or.inl ⟨(i / 2).toNat, by omega⟩)
        · exact Or.inr (Or.inr ⟨(i / 2).toNat, by omega⟩)
    · rw [changed_left _ _ lt, changed_left _ _ lt, changed_left _ _ (by omega)]
      by_cases e : i = -1
      · subst e; rfl
      · rw [changed_left _ _ (by omega), cb_fixed]
    · rw [changed_even, changed_even, changed_odd]
      cases j with
      | zero =>
        rw [show 2 * ((0 : Nat) : Int) - 1 = -1 by omega, changed_left _ _ (by omega)]
        simp only [tick, rule, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft]
        cases u.testBit 0 <;> cases v.testBit 0 <;> rfl
      | succ j =>
        rw [show 2 * ((j + 1 : Nat) : Int) - 1 = 2 * (j : Nat) + 1 by omega, changed_odd]
        simp only [tick, rule, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft]
        simp
        cases u.testBit (j + 1) <;> cases v.testBit (j + 1) <;> cases v.testBit j <;> rfl
    · rw [changed_odd, changed_odd, show 2 * (j : Int) + 1 - 1 = 2 * (j : Nat) by omega,
        show 2 * (j : Int) + 1 + 1 = 2 * ((j + 1 : Nat) : Int) by omega, changed_even, changed_even]
      simp only [tick, rule, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight]
      rw [Nat.add_comm 1 j]
      cases u.testBit j <;> cases v.testBit j <;> cases u.testBit (j + 1) <;> rfl

private theorem front_changed {u v m : Nat} (h : u % 2 ^ m = 0 ∧ v % 2 ^ m = 0 ∧
    (u.testBit m || v.testBit m) = true) : FrontAt (changed u v) (2 * m) := by
  obtain ⟨hu, hv, off⟩ := h
  have low : ∀ {w j : Nat}, w % 2 ^ m = 0 → j < m → w.testBit j = false := by
    intro w j hw hj
    have := Nat.testBit_mod_two_pow w m j
    rw [hw] at this
    simpa [hj] using this.symm
  refine ⟨by omega, fun i hi => ?_, fun n => ?_⟩
  · by_cases lt : i < 0
    · exact changed_left _ _ lt
    · by_cases e : i % 2 = 0
      · obtain ⟨j, rfl⟩ : ∃ j : Nat, i = 2 * j := ⟨(i / 2).toNat, by omega⟩
        rw [changed_even, low hu (by omega), cb_even e]
      · obtain ⟨j, rfl⟩ : ∃ j : Nat, i = 2 * j + 1 := ⟨(i / 2).toNat, by omega⟩
        rw [changed_odd, low hv (by omega), cb_odd (by omega)]; rfl
  · rw [changed_even, changed_odd] at n
    revert off n
    cases u.testBit m <;> cases v.testBit m <;> simp

/-- One finite change of the checkerboard is at `2 t + 4` at every `t = 2, 6, 10, …, 42`, so neither
the 2 nor the 4 in the speed gap can be lowered on its own. -/
theorem attained : ∃ x : Int → Bool, FinPert x ∧ FrontAt x 0 ∧ ¬ Lock x 0 ∧
    ∀ j : Nat, j < 11 → FrontAt (evol x (4 * j + 2)) (2 * (4 * j + 2 : Nat) + 4) := by
  have f : FrontAt (changed 0x821f0964a93f1d 0x1bc49156ba8cb) 0 :=
    front_changed (m := 0) (by decide)
  refine ⟨changed 0x821f0964a93f1d 0x1bc49156ba8cb, ⟨0, 112, ?_⟩, f, ?_, fun j hj => ?_⟩
  · intro i hi
    by_cases lt : i < 0
    · exact changed_left _ _ lt
    have high : ∀ {w k : Nat}, w < 2 ^ 56 → 56 ≤ k → w.testBit k = false := fun hw hk =>
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) hk))
    by_cases e : i % 2 = 0
    · obtain ⟨j, rfl⟩ : ∃ j : Nat, i = 2 * j := ⟨(i / 2).toNat, by omega⟩
      rw [changed_even, high (by decide) (by omega), cb_even e]
    · obtain ⟨j, rfl⟩ : ∃ j : Nat, i = 2 * j + 1 := ⟨(i / 2).toNat, by omega⟩
      rw [changed_odd, high (by decide) (by omega), cb_odd (by omega)]; rfl
  · rw [lock_iff f]; decide +kernel
  · rw [evol_changed (_, _)]
    have key : ∀ j < 11, ∀ s, s = Nat.repeat tick (4 * j + 2) (0x821f0964a93f1d, 0x1bc49156ba8cb) →
        s.1 % 2 ^ (4 * j + 4) = 0 ∧ s.2 % 2 ^ (4 * j + 4) = 0 ∧
          (s.1.testBit (4 * j + 4) || s.2.testBit (4 * j + 4)) = true := by
      intro j hj s e
      subst e
      revert j
      decide +kernel
    have := front_changed (key j hj _ rfl)
    rwa [show (2 * ((4 * j + 2 : Nat) : Int) + 4) = 2 * ((4 * j + 4 : Nat) : Int) by omega]

end Rule30CheckerboardFronts

/-!
# When the past of a change of the checkerboard locks

Change finitely many cells of the checkerboard, at least one. The row has exactly one past under
rule 30 (`Rule30CheckerboardLock`), and in every known case that past enters the lock. Whether it
always does is open. This module gives two tests for it and what a yes would imply.

* `enters_iff_outruns`: the past enters the lock exactly when at some tick `t` back it reaches more
  than `2 t + 4` cells to the left of the row's front.
* `growth_of_deadline`, `deadline_of_growth`: every change of at most `k` cells has locked by `T`
  ticks back, exactly when every front that has been unlocked for `T` ticks or more has more than `k`
  cells off the checkerboard among its first `k (3 T + 2) + 2`. The same `T` serves both.
* `exists_deadline`: if every change of at most `k` cells enters the lock, one `T` serves them all.
* `all_enter_iff`: so every finite change enters the lock if and only if, for every `k`, a front that
  has been unlocked for long enough has more than `k` cells off the checkerboard in a bounded window.
  Nothing is assumed there about the cells to the right.
* `deadline_two`, `not_deadline_two`: for two cells the least `T` is 19. So a front that has been
  unlocked for 19 ticks has at least three cells off the checkerboard among its first 120, and at tick
  `t` a front that starts unlocked at `p` has three among the first `2 t + 124` from `p` (`three_off`).
* `no_return`: if every finite change enters the lock, then no row but the checkerboard itself that
  is the checkerboard on both sides, in equal or in opposite phase, ever returns to a translate of
  itself.
-/

namespace Rule30CheckerboardLockEntry

open Rule30Jen (rule)
open Rule30Realization (evol)
open Rule30CheckerboardLock Rule30CheckerboardPerturbationCones Rule30CheckerboardFronts
open Rule30TwoColumnNotRegular (evol_clean_right)
open Rule30ZeroBoundaryBarriers (evol_local)

/-- The past of `y` is locked by `T` ticks back. -/
def EntersBy (T : Nat) (y : Int → Bool) : Prop :=
  ∃ (t : Nat) (z : Int → Bool) (L : Int), t ≤ T ∧ evol z t = y ∧ Lock z L

/-- The past of `y` enters the lock. -/
def Enters (y : Int → Bool) : Prop := ∃ T, EntersBy T y

/-- Every change of at least one and at most `k` cells of the checkerboard has locked by `T` ticks
back. -/
def Deadline (k T : Nat) : Prop :=
  ∀ ps : List Int, ps ≠ [] → ps.length ≤ k → EntersBy T (flipList ps)

/-- From tick `T` on, a row that started without a lock has more than `k` cells off the checkerboard
among the first `W` from its front: no `k` cells account for all of them. -/
def Growth (k T W : Nat) : Prop :=
  ∀ x : Int → Bool, (∀ L, ¬ Lock x L) → ∀ t, T ≤ t → ∀ p, FrontAt (evol x t) p →
    ∀ ps : List Int, ps.length ≤ k → ∃ i, p ≤ i ∧ i < p + W ∧ i ∉ ps ∧ evol x t i ≠ cb i

/-! ### Finite changes as lists -/

private theorem flipList_eq {ps : List Int} {i : Int} : flipList ps i = cb i ↔ i ∉ ps := by
  unfold flipList
  split <;> simp [*]

private theorem finPert_flipList (ps : List Int) : FinPert (flipList ps) := by
  have bound : ∃ R : Nat, ∀ i, i ∈ ps → -(R : Int) ≤ i ∧ i ≤ R := by
    induction ps with
    | nil => exact ⟨0, by simp⟩
    | cons a ps ih =>
      obtain ⟨R, h⟩ := ih
      refine ⟨R + a.natAbs, fun i hi => ?_⟩
      obtain rfl | m := List.mem_cons.mp hi
      · omega
      · have := h i m; omega
  obtain ⟨R, h⟩ := bound
  exact ⟨-R, R, fun i hi => flipList_eq.mpr fun m => by have := h i m; omega⟩

private theorem exists_flipList {y : Int → Bool} (fin : FinPert y) : ∃ ps, y = flipList ps := by
  obtain ⟨A, B, h⟩ := fin
  refine ⟨((List.range (B - A + 1).toNat).map fun n : Nat => A + n).filter fun i => y i != cb i, ?_⟩
  funext i
  by_cases m : y i = cb i
  · rw [m, flipList_eq.mpr]
    simp [m]
  · have inside : A ≤ i ∧ i ≤ B := by
      refine Classical.byContradiction fun n => m (h i (by omega))
    rw [flipList, ite_eq_left]
    · revert m; cases y i <;> cases cb i <;> simp
    · simp only [List.mem_filter, List.mem_map, List.mem_range, bne_iff_ne]
      exact ⟨⟨(i - A).toNat, by omega, by omega⟩, m⟩

private theorem past {y : Int → Bool} (fin : FinPert y) (T : Nat) : ∃ x, evol x T = y := by
  obtain ⟨_, R, h⟩ := fin
  exact ⟨_, evol_iterPred y R (fun i hi => h i (Or.inr hi)) T⟩

/-- Two ways back to one past: `s + t` ticks at once, or `t` ticks and then `s`. -/
private theorem past_unique {y : Int → Bool} (fin : FinPert y) {s t : Nat} {x z : Int → Bool}
    (hx : evol x (s + t) = y) (hz : evol z t = y) : evol x s = z := by
  obtain ⟨_, R, h⟩ := fin
  exact evol_unique_of_cb_right t _ _ R (by rw [← evol_add, hx, hz])
    fun i hi => by rw [← evol_add, hx]; exact h i (Or.inr hi)

private theorem front_of_change {y : Int → Bool} (fin : FinPert y) (ne : y ≠ cb) :
    ∃ p, FrontAt y p := by
  obtain ⟨A, _, h⟩ := fin
  refine Classical.byContradiction fun n => ne (funext fun i => ?_)
  refine Classical.byContradiction fun off => n ?_
  obtain ⟨p, -, f⟩ := front_exists (fun j hj => h j (Or.inl hj)) off
  exact ⟨p, f⟩

private theorem flipList_ne {ps : List Int} (ne : ps ≠ []) : flipList ps ≠ cb := by
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil ps ne
  exact fun e => flipList_eq.mp (congrFun e a) ha

/-! ### How far the past reaches -/

private theorem clean_before (x : Int → Bool) : ∀ (t : Nat) (p : Int),
    (∀ i, i < p → evol x t i = cb i) → ∀ i, i < p - 4 * t → x i = cb i
  | 0, p, h, i, hi => h i (by omega)
  | t + 1, p, h, i, hi =>
    clean_before x t (p - 4) (pre_clean_left _ _ p ((preAll_evol x t).pre _) h) i (by omega)

/-- A finite change of the checkerboard with its front at `p` enters the lock in its past exactly
when that past, at some tick `t` back, is off the checkerboard more than `2 t + 4` cells to the left
of `p`. -/
theorem enters_iff_outruns {y : Int → Bool} {p : Int} (fin : FinPert y) (f : FrontAt y p) :
    Enters y ↔ ∃ (t : Nat) (z : Int → Bool) (i : Int),
      evol z t = y ∧ i < p - (2 * t + 4) ∧ z i ≠ cb i := by
  constructor
  · rintro ⟨_, t, z, L, -, e, l⟩
    generalize hs : (L - p).toNat + t + 3 = s
    obtain ⟨x, h⟩ := past fin (s + t)
    refine ⟨s + t, x, L - 4 * s, h, by omega, ?_⟩
    rw [(front_exact x s L (past_unique fin h e ▸ l)).2]
    cases cb (L - 4 * s) <;> decide
  · rintro ⟨t, z, i, e, far, off⟩
    obtain ⟨q, le, g⟩ :=
      front_exists (clean_before z t p fun i hi => by rw [e]; exact f.2.1 i hi) off
    refine ⟨t, t, z, q, Nat.le_refl _, e, Classical.byContradiction fun un => ?_⟩
    obtain ⟨n, lt, h, -⟩ := unlocked_front z g un t
    have := front_unique (e ▸ h) f
    omega

/-! ### One deadline for both directions -/

/-- If a front that has been unlocked for `T` ticks always has more than `k` cells off the
checkerboard in some fixed window, then every change of at most `k` cells has locked by `T` ticks
back. -/
theorem deadline_of_growth {k T W : Nat} (h : Growth k T W) : Deadline k T := by
  intro ps ne len
  obtain ⟨x, e⟩ := past (finPert_flipList ps) T
  obtain ⟨p, f⟩ := front_of_change (finPert_flipList ps) (flipList_ne ne)
  refine Classical.byContradiction fun n => ?_
  obtain ⟨i, -, -, out, off⟩ := h x (fun L l => n ⟨T, x, L, Nat.le_refl _, e, l⟩) T (Nat.le_refl _)
    p (e ▸ f) ps len
  exact off (by rw [e]; exact flipList_eq.mpr out)

/-- If every change of at most `k` cells has locked by `T` ticks back, then a front that has been
unlocked for `T` ticks or more has more than `k` cells off the checkerboard among its first
`k (3 T + 2) + 2`. Each cell costs at most one screening cone, and the time stays the same. -/
theorem growth_of_deadline {k T : Nat} (h : Deadline k T) : Growth k T (k * (3 * T + 2) + 2) := by
  induction k with
  | zero =>
    intro x _ t _ p f ps len
    obtain ⟨i, l, r, off⟩ := front_off f
    exact ⟨i, l, by omega, by simp [List.length_eq_zero_iff.mp (Nat.le_zero.mp len)], off⟩
  | succ k ih =>
    intro x un t late p f ps len
    have ih := ih (fun qs ne len => h qs ne (by omega)) x un t late p f
    rw [Nat.succ_mul]
    generalize k * (3 * T + 2) = m at ih ⊢
    refine Classical.byContradiction fun none => ?_
    have all : ∀ i, p ≤ i → i < p + m + 3 * T + 4 → evol x t i ≠ cb i → i ∈ ps := fun i l r off =>
      Classical.byContradiction fun out => none ⟨i, l, by omega, out, off⟩
    -- all of `ps` is off the checkerboard in the first window, and nothing else is off in the second
    have here : ∀ i, i ∈ ps → p ≤ i ∧ i < p + m + 2 ∧ evol x t i ≠ cb i := by
      have full : (ps.filter fun i => decide (p ≤ i ∧ i < p + m + 2 ∧ evol x t i ≠ cb i)).length =
          ps.length := by
        refine Classical.byContradiction fun short => ?_
        obtain ⟨i, l, r, out, off⟩ := ih _ (Nat.le_of_lt_succ
          (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_ne (List.length_filter_le _ ps) short) len))
        exact out (List.mem_filter.mpr ⟨all i l (by omega) off, by simp [off]; omega⟩)
      intro i hi
      simpa using List.length_filter_eq_length_iff.mp full i hi
    obtain ⟨i, l, r, -, off⟩ := ih [] (by simp)
    obtain ⟨s, z, L, le, e, lock⟩ := h ps (List.ne_nil_of_mem (all i l (by omega) off)) len
    have right : ∀ i, p + m + 1 < i → evol z s i = cb i := fun i hi => by
      rw [e, flipList_eq]; intro m; have := here i m; omega
    have place := lock_pos_le_of_cb_right s z _ L right lock
    have back : evol (evol x (t - s)) s = evol x t := by rw [← evol_add, show t - s + s = t by omega]
    refine un _ (lock_run x (t - s) L (evol_lock_of_screened_cluster s _ z (p + m + 1) L (by omega)
      (fun i hi => ?_) (fun i hi hi' => ?_) (fun i hi _ => right i hi) lock))
    · rw [back, e]
      by_cases mem : i ∈ ps
      · have := (here i mem).2.2
        rw [flipList, ite_eq_left mem]
        revert this; cases evol x t i <;> cases cb i <;> simp
      · rw [flipList_eq.mpr mem]
        by_cases lt : i < p
        · exact f.2.1 i lt
        · exact Classical.byContradiction fun off => mem (all i (by omega) (by omega) off)
    · rw [back]
      refine Classical.byContradiction fun off => ?_
      have := here i (all i (by omega) (by omega) off)
      omega

/-! ### One deadline for all changes of at most `k` cells -/

private theorem entersBy_shift {T : Nat} {y : Int → Bool} {d : Int} (ev : d % 2 = 0)
    (h : EntersBy T y) : EntersBy T (shiftCfg d y) := by
  obtain ⟨t, z, L, le, e, l⟩ := h
  exact ⟨t, shiftCfg d z, L - d, le, by funext i; rw [evol_shift, e]; rfl, lock_shift ev l⟩

private theorem entersBy_mono {S T : Nat} {y : Int → Bool} (le : S ≤ T) (h : EntersBy S y) :
    EntersBy T y := by
  obtain ⟨t, z, L, lt, h⟩ := h
  exact ⟨t, z, L, Nat.le_trans lt le, h⟩

/-- Rows that agree outside `W` cells are finitely many, so one time serves all that enter. -/
private theorem bounded : ∀ (W : Nat) (b : Int → Bool), ∃ M, ∀ y : Int → Bool,
    (∀ i, i < 0 ∨ (W : Int) ≤ i → y i = b i) → Enters y → EntersBy M y
  | 0, b => by
    by_cases h : Enters b
    · obtain ⟨M, m⟩ := h
      refine ⟨M, fun y e _ => ?_⟩
      rwa [show y = b from funext fun i => e i (by omega)]
    · refine ⟨0, fun y e r => absurd ?_ h⟩
      rwa [show y = b from funext fun i => e i (by omega)] at r
  | W + 1, b => by
    obtain ⟨M, m⟩ := bounded W fun i => if i = W then false else b i
    obtain ⟨N, n⟩ := bounded W fun i => if i = W then true else b i
    refine ⟨max M N, fun y e r => ?_⟩
    have fits : ∀ v, y W = v → ∀ i, i < 0 ∨ (W : Int) ≤ i → y i = if i = W then v else b i := by
      intro v hv i hi
      by_cases at_W : i = W
      · rw [ite_eq_left at_W, at_W, hv]
      · rw [ite_eq_right at_W, e i (by omega)]
    cases v : y W
    · exact entersBy_mono (Nat.le_max_left _ _) (m y (fits _ v) r)
    · exact entersBy_mono (Nat.le_max_right _ _) (n y (fits _ v) r)

/-- If every change of at most `k` cells enters the lock, one deadline serves them all. -/
theorem exists_deadline {k : Nat}
    (h : ∀ ps : List Int, ps ≠ [] → ps.length ≤ k → Enters (flipList ps)) : ∃ T, Deadline k T := by
  induction k with
  | zero => exact ⟨0, fun ps ne len => absurd (List.length_eq_zero_iff.mp (Nat.le_zero.mp len)) ne⟩
  | succ k ih =>
    obtain ⟨T, d⟩ := ih fun ps ne len => h ps ne (by omega)
    have g := growth_of_deadline d
    generalize k * (3 * T + 2) + 2 = W at g
    obtain ⟨M, m⟩ := bounded W cb
    refine ⟨max T M, fun ps ne len => ?_⟩
    obtain ⟨x, e⟩ := past (finPert_flipList ps) (max T M)
    obtain ⟨p, f⟩ := front_of_change (finPert_flipList ps) (flipList_ne ne)
    refine Classical.byContradiction fun n => n ?_
    -- more than `k` of the changed cells lie in one window, so all of them do
    have near : ∀ a, a ∈ ps → p ≤ a ∧ a < p + W := by
      intro a ha
      refine Classical.byContradiction fun far => ?_
      obtain ⟨i, l, r, out, off⟩ := g x (fun L l => n ⟨_, x, L, Nat.le_refl _, e, l⟩) _
        (Nat.le_max_left _ _) p (e ▸ f) (ps.erase a) (by rw [List.length_erase_of_mem ha]; omega)
      rw [e] at off
      have mem : i ∈ ps := Classical.byContradiction fun m => off (flipList_eq.mpr m)
      have other : i ≠ a := fun e => far (e ▸ ⟨l, r⟩)
      exact out ((List.mem_erase_of_ne other).mpr mem)
    have ev := f.1
    obtain ⟨R, r⟩ := h ps ne len
    have := entersBy_shift (d := -p) (by omega) (m (shiftCfg p (flipList ps)) (fun i hi => by
      rw [shiftCfg, flipList_eq.mpr (fun m => by have := near _ m; omega), Int.add_comm,
        cb_even_add p ev]) ⟨R, entersBy_shift ev r⟩)
    rw [show shiftCfg (-p) (shiftCfg p (flipList ps)) = flipList ps from
      funext fun i => congrArg (flipList ps) (show i + -p + p = i by omega)] at this
    exact entersBy_mono (Nat.le_max_right _ _) this

/-- The open question, run forward. Every finite change of the checkerboard enters the lock if and
only if for every `k` there are a time and a window such that a front that has been unlocked for that
time has more than `k` cells off the checkerboard in that window, whatever stands to the right. -/
theorem all_enter_iff : (∀ y, FinPert y → y ≠ cb → Enters y) ↔ ∀ k, ∃ T W, Growth k T W := by
  constructor
  · intro h k
    obtain ⟨T, d⟩ := exists_deadline (k := k) fun ps ne _ =>
      h _ (finPert_flipList ps) (flipList_ne ne)
    exact ⟨T, _, growth_of_deadline d⟩
  · intro h y fin ne
    obtain ⟨ps, rfl⟩ := exists_flipList fin
    obtain ⟨T, W, g⟩ := h ps.length
    refine ⟨T, deadline_of_growth g ps ?_ (Nat.le_refl _)⟩
    rintro rfl
    exact ne (funext fun i => flipList_eq.mpr (by simp))

/-! ### Two cells, nineteen ticks -/

/-- Every change of one or two cells has locked by 19 ticks back. -/
theorem deadline_two : Deadline 2 19 := by
  have one : ∀ a : Int, EntersBy 19 (flip1 a) := by
    intro a
    have e := evol_iterPred (flip1 a) a (fun i hi => by simp [flip1, show i ≠ a by omega]) 11
    by_cases ev : a % 2 = 0
    · exact ⟨11, _, _, by omega, e, single_cell_even_lock a ev 11 (by omega) _ e⟩
    · exact ⟨11, _, _, by omega, e, single_cell_odd_lock a (by omega) 11 (by omega) _ e⟩
  have two : ∀ a b : Int, a < b → EntersBy 19 (flip2 a b) := by
    intro a b lt
    obtain ⟨z, L, e, l⟩ := two_cell_perturbation_enters_lock a b lt
    exact ⟨19, z, L, Nat.le_refl _, e, l⟩
  intro ps ne len
  match ps, ne, len with
  | [a], _, _ =>
    rw [show flipList [a] = flip1 a by funext i; simp [flipList, flip1]]
    exact one a
  | [a, b], _, _ =>
    obtain lt | rfl | lt := Int.lt_trichotomy a b
    · rw [show flipList [a, b] = flip2 a b by funext i; simp [flipList, flip2]]
      exact two a b lt
    · rw [show flipList [a, a] = flip1 a by funext i; simp [flipList, flip1]]
      exact one a
    · rw [show flipList [a, b] = flip2 b a by funext i; simp [flipList, flip2, or_comm]]
      exact two b a lt

/-- Nineteen is the least deadline for two cells: the cells 1 and 13 have not locked 18 ticks
back. -/
theorem not_deadline_two : ¬ Deadline 2 18 := by
  intro h
  obtain ⟨t, z, L, le, e, l⟩ := h [1, 13] (by simp) (by simp)
  rw [show flipList [1, 13] = flip2 1 13 by funext i; simp [flipList, flip2]] at e
  have fin : FinPert (flip2 1 13) := ⟨1, 13, fun i hi => by
    simp [flip2, show ¬ (i = 1 ∨ i = 13) by omega]⟩
  obtain ⟨x, h⟩ := past fin 18
  have back := past_unique fin (s := 18 - t) (by rwa [show 18 - t + t = 18 by omega]) e
  exact two_cell_not_locked_at_18 x h ⟨_, lock_run x (18 - t) L (back ▸ l)⟩

/-- Growth without following the front. If `T` and `W` serve `k`, a front that starts unlocked at `p`
has, at every tick `t` from `T` on, more than `k` cells off the checkerboard among the first
`2 t + 4 + W` from `p`. -/
theorem growth_in_place {k T W : Nat} (h : Growth k T W) {x : Int → Bool} {p : Int}
    (f : FrontAt x p) (un : ¬ Lock x p) {t : Nat} (late : T ≤ t) (ps : List Int)
    (len : ps.length ≤ k) :
    ∃ i, p ≤ i ∧ i < p + 2 * t + 4 + W ∧ i ∉ ps ∧ evol x t i ≠ cb i := by
  obtain ⟨n, le, g, -⟩ := unlocked_front x f un t
  obtain ⟨i, l, r, out, off⟩ :=
    h x (fun L l => un (front_unique f (front_of_lock l) ▸ l)) t late _ g ps len
  exact ⟨i, by omega, by omega, out, off⟩

/-- From tick 19 on, a front that starts unlocked at `p` has at least three cells off the
checkerboard among the first `2 t + 124` from `p`. -/
theorem three_off {x : Int → Bool} {p : Int} (f : FrontAt x p) (un : ¬ Lock x p) {t : Nat}
    (late : 19 ≤ t) : ∃ a b c : Int, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∀ i, i ∈ [a, b, c] → p ≤ i ∧ i < p + 2 * t + 124 ∧ evol x t i ≠ cb i := by
  have next := growth_in_place (growth_of_deadline deadline_two) f un late
  obtain ⟨a, la, ra, -, oa⟩ := next [] (by simp)
  obtain ⟨b, lb, rb, nb, ob⟩ := next [a] (by simp)
  obtain ⟨c, lc, rc, nc, oc⟩ := next [a, b] (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at nb nc
  refine ⟨a, b, c, fun e => nb e.symm, fun e => nc.1 e.symm, fun e => nc.2 e.symm, ?_⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  obtain rfl | rfl | rfl := hi
  · exact ⟨la, by omega, oa⟩
  · exact ⟨lb, by omega, ob⟩
  · exact ⟨lc, by omega, oc⟩

/-! ### Rows that return -/

/-- A finite change of the checkerboard whose past enters the lock never returns to a translate of
itself: the lock asks for four cells a tick, and the right end makes one. That a locked row falls
behind its right end is also `Rule30TwoColumnNotRegular.lock_lags`. -/
theorem not_translate_of_enters {y : Int → Bool} (fin : FinPert y) (ne : y ≠ cb) (h : Enters y)
    {t : Nat} (pos : 0 < t) (d : Int) : ¬ ∀ i, evol y t (i + d) = y i := by
  intro g
  obtain ⟨_, s, z, L, -, e, l⟩ := h
  obtain ⟨A, B, out⟩ := fin
  have right : ∀ i, B < i → y i = cb i := fun i hi => out i (Or.inr hi)
  have ev : d % 2 = 0 := by
    have a := g (B + t + d.natAbs + 1)
    rw [evol_clean_right y B right t _ (by omega), right _ (by omega)] at a
    unfold cb at a
    have := decide_eq_decide.mp a
    omega
  have moved : evol z t = shiftCfg (-d) z := by
    have y_moved : evol y t = shiftCfg (-d) y := funext fun i => by
      rw [shiftCfg, ← g, show i + -d + d = i by omega]
    have later : evol (evol z t) s = evol y t := by rw [← evol_add, Nat.add_comm, evol_add, e]
    refine evol_unique_of_cb_right s _ _ (B + t) ?_ fun i hi => by
      rw [later, evol_clean_right y B right t i hi]
    rw [later, y_moved]
    funext i
    rw [evol_shift, e]; rfl
  have four : d = 4 * t := by
    have late : Lock (evol z t) (L - -d) := by rw [moved]; exact lock_shift (by omega) l
    have := front_unique (front_of_lock (lock_run z t _ late)) (front_of_lock l)
    omega
  have back : ∀ n : Nat, ∀ i, B - 3 * n < i → y i = cb i := by
    intro n
    induction n with
    | zero => intro i hi; exact right i (by omega)
    | succ n ih =>
      intro i hi
      rw [← g i, evol_clean_right y _ ih t _ (by omega), Int.add_comm, cb_even_add d ev]
  exact ne (funext fun i => back ((B - i).toNat + 1) i (by omega))

/-- If every finite change of the checkerboard enters the lock, then no row `y ≠ cb` that is the
checkerboard far to the left, and far to the right in equal or in opposite phase, ever returns to a
translate of itself. -/
theorem no_return (entry : ∀ y, FinPert y → y ≠ cb → Enters y) {y : Int → Bool} {a b : Int}
    (left : ∀ i, i < a → y i = cb i)
    (right : (∀ i, b < i → y i = cb i) ∨ ∀ i, b < i → y i = !cb i) (ne : y ≠ cb)
    {t : Nat} (pos : 0 < t) (d : Int) : ¬ ∀ i, evol y t (i + d) = y i := by
  intro g
  obtain same | opposite := right
  · have fin : FinPert y := ⟨a, b, fun i hi => hi.elim (left i) (same i)⟩
    exact not_translate_of_enters fin ne (entry y fin ne) pos d g
  -- two copies an odd distance apart are a finite change, and it returns when `y` does
  obtain ⟨D, odd, pos', far⟩ : ∃ D : Int, D % 2 = 1 ∧ 0 < D ∧ b + 2 * t + 2 * d.natAbs + 2 < a + D :=
    ⟨2 * ((b - a).toNat + t + d.natAbs + 2) + 1, by omega, by omega, by omega⟩
  have flip : ∀ i, cb (i - D) = !cb i := fun i => by
    rw [show i - D = (-D - 1) + (i + 1) by omega, cb_even_add _ (by omega), cb_add_one]
  generalize hw : (fun i => if i < a + D then y i else y (i - D)) = w
  have near : ∀ i, i < a + D → w i = y i := fun i hi => by simp [← hw, hi]
  have beyond : ∀ i, b < i → w i = shiftCfg (-D) y i := by
    intro i hi
    rw [shiftCfg, show i + -D = i - D by omega]
    by_cases lt : i < a + D
    · rw [near i lt, opposite i hi, left (i - D) (by omega), flip]
    · simp [← hw, lt]
  have fin : FinPert w := ⟨a, b + D, fun i hi => by
    obtain lt | gt := hi
    · rw [near i (by omega), left i lt]
    · rw [beyond i (by omega), shiftCfg, show i + -D = i - D by omega, opposite _ (by omega), flip,
        Bool.not_not]⟩
  have wne : w ≠ cb := fun e => by
    have := congrFun e (b + 1)
    rw [near _ (by omega), opposite _ (by omega)] at this
    revert this; cases cb (b + 1) <;> decide
  refine not_translate_of_enters fin wne (entry w fin wne) pos d fun i => ?_
  by_cases lt : i ≤ b + t + d.natAbs
  · rw [evol_local (x := y) (a := i + d - t) (b := i + d + t) (fun j _ _ => near j (by omega)) t _
      (by omega) (by omega), g, near i (by omega)]
  · rw [evol_local (x := shiftCfg (-D) y) (a := i + d - t) (b := i + d + t)
      (fun j _ _ => beyond j (by omega)) t _ (by omega) (by omega), evol_shift,
      show i + d + -D = i + -D + d by omega, g, beyond i (by omega)]
    rfl

end Rule30CheckerboardLockEntry

end Rule30Submission
