module

public import Outside

/-! Periods below 36. Two neighbouring columns beside a black left-moving diagonal cannot both repeat with a common
    period below 36, whatever stands on their right, except at 14 and 28 with one word along the diagonal. One search
    over all windows of letters at once shows it: a table holds one bit for every window. A black wall excludes that
    word too, so beside a wall the least period is 36, and the additions black, white, white, black, white, white, ...
    reach it from a start of 15 cells. -/
@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Hearing
open Rule30Jen Rule30Realization Rule30GrowingRing

/-! ### Many words in one number
Letter `i` of word `r` is bit `i*w+r`, or bit `r*w+i` for words written one after the other. -/

/-- Lanes `k+1` and `k+2` of every word packed in `x`. -/
def rows (w x : Nat) : Nat → Nat × Nat
  | 0 => (x,0)
  | k+1 => ((rows w x k).2, ((rows w x k).1 >>> w) ^^^ ((rows w x k).1 ||| (rows w x k).2))

theorem rows_ok (w x r k : Nat) : ∀ i,
    (rows w x k).1.testBit (i*w+r) = ln (fun j => x.testBit (j*w+r)) (k+1) i ∧
    (rows w x k).2.testBit (i*w+r) = ln (fun j => x.testBit (j*w+r)) (k+2) i := by
  induction k with
  | zero => intro i; simp [rows, ln]
  | succ k ih =>
    intro i
    refine ⟨(ih i).2, ?_⟩
    rw [rows, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight,
      show w+(i*w+r) = (i+1)*w+r by rw [Nat.succ_mul]; omega, (ih _).1, (ih i).1, (ih i).2, ← ln_step]

def pack (w : Nat) : List Nat → Nat
  | [] => 0
  | x :: l => x ||| pack w l <<< w

theorem pack_ok (w : Nat) : ∀ (l : List Nat), (∀ x ∈ l, x < 2^w) → ∀ j x, l[j]? = some x →
    ∀ r, r < w → (pack w l).testBit (j*w+r) = x.testBit r := by
  intro l
  induction l with
  | nil => intro _ j x e; simp at e
  | cons y l ih =>
    intro b j x e r hr
    rw [pack, Nat.testBit_or, Nat.testBit_shiftLeft]
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at e
      subst e
      simp [show ¬ w ≤ r by omega]
    | succ j =>
      rw [List.getElem?_cons_succ] at e
      have g : w ≤ (j+1)*w+r := by rw [Nat.succ_mul]; omega
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (b y (by simp)) (Nat.pow_le_pow_right (by omega) g)),
        show (j+1)*w+r-w = j*w+r by rw [Nat.succ_mul]; omega,
        ih (fun x hx => b x (by simp [hx])) j x e r hr]
      simp [g]

/-! ### Tables with one bit for every window -/

/-- Bit `w` of the table is bit `i` of `w`, for all `w` of `q` bits. -/
def tab : Nat → Nat → Nat
  | 0, _ => 0
  | q+1, i => if i = q then (2^2^q-1) <<< 2^q else tab q i ||| tab q i <<< 2^q

theorem tab_ok : ∀ q i w, tab q i < 2^2^q ∧ (i < q → w < 2^q → (tab q i).testBit w = w.testBit i) := by
  intro q
  induction q with
  | zero => intro i w; exact ⟨by simp [tab], fun h => by omega⟩
  | succ q ih =>
    intro i w
    have d : 2^(q+1) = 2^q+2^q := by rw [Nat.pow_succ]; omega
    have hi (v : Nat) (l : ¬ v < 2^q) (l' : v < 2^(q+1)) : ∃ u, u < 2^q ∧ v = 2^q+u :=
      ⟨v-2^q, by omega, by omega⟩
    constructor
    · refine Nat.lt_pow_two_of_testBit _ fun j hj => ?_
      rw [tab]
      split
      · rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
        simp; omega
      · rw [Nat.testBit_or, Nat.testBit_shiftLeft,
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (ih i 0).1 (Nat.pow_le_pow_right (by omega) (by omega))),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (ih i 0).1 (Nat.pow_le_pow_right (by omega) (by omega)))]
        simp
    · intro l hw
      rw [tab]
      by_cases c : w < 2^q
      · split
        · rename_i e
          rw [Nat.testBit_shiftLeft, e, Nat.testBit_lt_two_pow c]
          simp [show ¬ 2^q ≤ w by omega]
        · rw [Nat.testBit_or, Nat.testBit_shiftLeft, (ih i w).2 (by omega) c]
          simp [show ¬ 2^q ≤ w by omega]
      · obtain ⟨u, hu, rfl⟩ := hi w c hw
        split
        · rename_i e
          rw [Nat.testBit_shiftLeft, e, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hu,
            Nat.testBit_two_pow_sub_one]
          simp [hu]
        · rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_two_pow_add_gt (by omega),
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (ih i 0).1 (Nat.pow_le_pow_right (by omega) (by omega)))]
          simp [(ih i u).2 (by omega) hu]

/-- Letter `i` may have been anything: join the two windows that differ there. -/
def swap (q i x : Nat) : Nat :=
  x ||| (x &&& tab q i) >>> 2^i ||| (x &&& ((2^2^q-1) ^^^ tab q i)) <<< 2^i

private theorem add_bit {i v w : Nat} (a : v.testBit i = false) (b : w.testBit i = true)
    (e : ∀ j, j ≠ i → v.testBit j = w.testBit j) : w = 2^i+v := by
  have h : w/2^i/2 = v/2^i/2 := by
    refine Nat.eq_of_testBit_eq fun j => ?_
    have := e (j+1+i) (by omega)
    rw [← Nat.testBit_succ, ← Nat.testBit_succ, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    exact this.symm
  have l : w%2^i = v%2^i := by
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases c : j < i
    · rw [e j (by omega)]
    · simp [c]
  rw [Nat.testBit_eq_decide_div_mod_eq] at a b
  simp only [decide_eq_false_iff_not, decide_eq_true_eq] at a b
  have s : w/2^i = v/2^i+1 := by omega
  have x := Nat.div_add_mod w (2^i)
  have y := Nat.div_add_mod v (2^i)
  rw [s, l, Nat.mul_add] at x
  omega

theorem swap_ok {q i x v w : Nat} (hi : i < q) (hv : v < 2^q) (hw : w < 2^q)
    (e : ∀ j, j < q → j ≠ i → v.testBit j = w.testBit j) (h : x.testBit w = true) :
    (swap q i x).testBit v = true := by
  have e' : ∀ j, j ≠ i → v.testBit j = w.testBit j := by
    intro j hj
    by_cases c : j < q
    · exact e j c hj
    · have m := Nat.pow_le_pow_right (n := 2) (by omega) (show q ≤ j by omega)
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
  rw [swap, Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  cases a : v.testBit i <;> cases b : w.testBit i
  · rw [Nat.eq_of_testBit_eq (x := v) (y := w) fun j => by
      by_cases c : j = i
      · rw [c, a, b]
      · exact e' j c, h]; rfl
  · rw [← add_bit a b e', Nat.testBit_and, h, (tab_ok q i w).2 hi hw, b]; simp
  · have s := add_bit b a (fun j hj => (e' j hj).symm)
    have g : (x &&& ((2^2^q-1) ^^^ tab q i)).testBit w = true := by
      rw [Nat.testBit_and, h, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, (tab_ok q i w).2 hi hw, b]
      simp [hw]
    rw [show v-2^i = w by omega, g]
    simp [show 2^i ≤ v by omega]
  · rw [Nat.eq_of_testBit_eq (x := v) (y := w) fun j => by
      by_cases c : j = i
      · rw [c, a, b]
      · exact e' j c, h]; rfl

/-- `w` is the window of `q` letters of `d` at time `t`; letter `j` stays in place `j%q`. -/
def Window (q : Nat) (d : Nat → Bool) (t w : Nat) : Prop :=
  w < 2^q ∧ ∀ j, j < q → w.testBit ((t+j)%q) = d (t+j)

private theorem word_exists (f : Nat → Bool) : ∀ q, ∃ w, w < 2^q ∧ ∀ i, i < q → w.testBit i = f i := by
  intro q
  induction q with
  | zero => exact ⟨0, by simp, fun i hi => by omega⟩
  | succ q ih =>
    obtain ⟨w, hw, e⟩ := ih
    have d : 2^(q+1) = 2^q+2^q := by rw [Nat.pow_succ]; omega
    cases c : f q with
    | false =>
      refine ⟨w, by omega, fun i hi => ?_⟩
      by_cases l : i = q
      · rw [l, Nat.testBit_lt_two_pow hw, c]
      · exact e i (by omega)
    | true =>
      refine ⟨2^q+w, by omega, fun i hi => ?_⟩
      by_cases l : i = q
      · rw [l, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hw, c]; rfl
      · rw [Nat.testBit_two_pow_add_gt (by omega)]; exact e i (by omega)

private theorem place {q t a b : Nat} (ha : a < q) (hb : b < q) (e : (t+a)%q = (t+b)%q) : a = b := by
  rcases Nat.le_total a b with l | l
  · have := Nat.sub_mod_eq_zero_of_mod_eq e.symm
    rw [show t+b-(t+a) = b-a by omega, Nat.mod_eq_of_lt (by omega)] at this
    omega
  · have := Nat.sub_mod_eq_zero_of_mod_eq e
    rw [show t+a-(t+b) = a-b by omega, Nat.mod_eq_of_lt (by omega)] at this
    omega

private theorem at_place {q : Nat} (t : Nat) {i : Nat} (hi : i < q) : ∃ j, j < q ∧ (t+j)%q = i := by
  have m := Nat.mod_lt t (show 0 < q by omega)
  have d := Nat.div_add_mod t q
  by_cases l : t%q ≤ i
  · refine ⟨i-t%q, by omega, ?_⟩
    rw [show t+(i-t%q) = q*(t/q)+i by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  · refine ⟨i+q-t%q, by omega, ?_⟩
    rw [show t+(i+q-t%q) = q*(t/q)+(q+i) by omega, Nat.mul_add_mod, Nat.add_mod_left, Nat.mod_eq_of_lt hi]

theorem window_exists {q : Nat} (hq : 0 < q) (d : Nat → Bool) (t : Nat) : ∃ w, Window q d t w := by
  induction t with
  | zero =>
    obtain ⟨w, hw, e⟩ := word_exists d q
    exact ⟨w, hw, fun j hj => by rw [Nat.zero_add, Nat.mod_eq_of_lt hj]; exact e j hj⟩
  | succ t ih =>
    obtain ⟨v, -, e⟩ := ih
    obtain ⟨w, hw, e'⟩ := word_exists (fun i => if i = t%q then d (t+q) else v.testBit i) q
    refine ⟨w, hw, fun j hj => ?_⟩
    rw [e' _ (Nat.mod_lt _ hq)]
    by_cases l : j+1 = q
    · rw [show t+1+j = t+q by omega, Nat.add_mod_right, ite_eq_left rfl]
    · rw [ite_eq_right, show t+1+j = t+(j+1) by omega, e _ (by omega)]
      intro c
      rw [show t+1+j = t+(j+1) by omega] at c
      exact absurd (place (q := q) (t := t) (a := j+1) (b := 0) (by omega) hq c) (by omega)

theorem window_step {q t v w : Nat} {d : Nat → Bool} (hv : Window q d t v) (hw : Window q d (t+1) w) :
    ∀ j, j < q → j ≠ t%q → w.testBit j = v.testBit j := by
  intro i hi ne
  obtain ⟨j, hj, rfl⟩ := at_place t hi
  have z : j ≠ 0 := fun z => ne (by rw [z]; rfl)
  have a := hw.2 (j-1) (by omega)
  rw [show t+1+(j-1) = t+j by omega] at a
  rw [a, hv.2 j hj]

/-- One bit for every window: is lane `p` black there? The second factor puts the window at time `i`. -/
def black (p i : Nat) : Nat :=
  ((rows (2^(p/2+1)) (pack (2^(p/2+1)) ((List.range (2*(p/2+1))).map fun j => tab (p/2+1) (j%(p/2+1)))) (p-1)).1
    >>> ((i%(p/2+1))*2^(p/2+1))) % 2^2^(p/2+1)

theorem black_ok {p t i w : Nat} {d : Nat → Bool} (hp : 0 < p) (e : i%(p/2+1) = t%(p/2+1))
    (hw : Window (p/2+1) d t w) (b : ln d p t = true) : (black p i).testBit w = true := by
  obtain ⟨p, rfl⟩ : ∃ k, p = k+1 := ⟨p-1, by omega⟩
  generalize hq : (p+1)/2+1 = q at *
  have m := Nat.mod_lt t (show 0 < q by omega)
  rw [black, hq, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.add_sub_cancel, (rows_ok _ _ _ _ _).1, e,
    ← b, decide_eq_true hw.1, Bool.true_and]
  refine ln_local _ _ _ _ _ fun j hj => ?_
  rw [pack_ok (2^q) _ (fun x hx => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
      exact (tab_ok _ _ 0).1) (t%q+j) (tab q ((t%q+j)%q))
      (by rw [List.getElem?_map, List.getElem?_range (by omega)]; rfl) w hw.1,
    (tab_ok q _ w).2 (Nat.mod_lt _ (by omega)) hw.1, ← hw.2 j (by omega), Nat.mod_add_mod]

/-- The windows at time `i` that have `i` ticks of black lane `p` behind them. -/
def past (p : Nat) : Nat → Nat
  | 0 => black p 0
  | i+1 => black p (i+1) &&& swap (p/2+1) (i%(p/2+1)) (past p i)

theorem past_ok {p : Nat} {d : Nat → Bool} (hp : 0 < p) (b : ∀ t, ln d p t = true) (m : Nat) :
    ∀ i w, Window (p/2+1) d (i+(p/2+1)*m) w → (past p i).testBit w = true := by
  intro i
  induction i with
  | zero => intro w hw; exact black_ok hp (by rw [Nat.add_mul_mod_self_left]) hw (b _)
  | succ i ih =>
    intro w hw
    obtain ⟨v, hv⟩ := window_exists (show 0 < p/2+1 by omega) d (i+(p/2+1)*m)
    rw [show i+1+(p/2+1)*m = i+(p/2+1)*m+1 by omega] at hw
    rw [past, Nat.testBit_and, black_ok hp (by
      rw [show i+(p/2+1)*m+1 = i+1+(p/2+1)*m by omega, Nat.add_mul_mod_self_left]) hw (b _), Bool.true_and]
    refine swap_ok (Nat.mod_lt _ (by omega)) hw.1 hv.1 ?_ (ih v hv)
    have := window_step hv hw
    rwa [Nat.add_mul_mod_self_left] at this

/-- The windows at time `i` that have `n` ticks of black lane `p` ahead of them. -/
def future (p : Nat) : Nat → Nat → Nat
  | 0, i => black p i
  | n+1, i => black p i &&& swap (p/2+1) (i%(p/2+1)) (future p n (i+1))

theorem future_ok {p : Nat} {d : Nat → Bool} (hp : 0 < p) (b : ∀ t, ln d p t = true) (m : Nat) :
    ∀ n i w, Window (p/2+1) d (i+(p/2+1)*m) w → (future p n i).testBit w = true := by
  intro n
  induction n with
  | zero => intro i w hw; exact black_ok hp (by rw [Nat.add_mul_mod_self_left]) hw (b _)
  | succ n ih =>
    intro i w hw
    obtain ⟨v, hv⟩ := window_exists (show 0 < p/2+1 by omega) d (i+(p/2+1)*m+1)
    rw [future, Nat.testBit_and, black_ok hp (by rw [Nat.add_mul_mod_self_left]) hw (b _), Bool.true_and]
    refine swap_ok (Nat.mod_lt _ (by omega)) hw.1 hv.1 (fun j hj ne => ?_)
      (ih (i+1) v (by rw [show i+1+(p/2+1)*m = i+(p/2+1)*m+1 by omega]; exact hv))
    exact (window_step hw hv j hj (by rwa [Nat.add_mul_mod_self_left])).symm

/-! ### From the windows that are left, letter by letter -/

/-- The places of the black bits of a table of `2^q` bits, raised by `o`. -/
def bits : Nat → Nat → Nat → List Nat
  | 0, x, o => if x%2 = 1 then [o] else []
  | q+1, x, o => if x = 0 then [] else bits q (x % 2^2^q) o ++ bits q (x >>> 2^q) (o+2^q)

theorem bits_ok : ∀ q x o w, x.testBit w = true → w < 2^q → o+w ∈ bits q x o := by
  intro q
  induction q with
  | zero =>
    intro x o w h l
    obtain rfl : w = 0 := by simpa using l
    simpa [bits] using h
  | succ q ih =>
    intro x o w h l
    have d : 2^(q+1) = 2^q+2^q := by rw [Nat.pow_succ]; omega
    rw [bits]
    split
    · rename_i z; simp [z] at h
    · by_cases c : w < 2^q
      · refine List.mem_append_left _ (ih _ _ _ ?_ c)
        rw [Nat.testBit_mod_two_pow, h, decide_eq_true c]; rfl
      · refine List.mem_append_right _ ?_
        have := ih (x >>> 2^q) (o+2^q) (w-2^q)
          (by rw [Nat.testBit_shiftRight, show 2^q+(w-2^q) = w by omega]; exact h) (by omega)
        rwa [show o+2^q+(w-2^q) = o+w by omega] at this

theorem bits_lt : ∀ q x o v, v ∈ bits q x o → v < o+2^q := by
  intro q
  induction q with
  | zero => intro x o v h; rw [bits] at h; split at h <;> simp at h; omega
  | succ q ih =>
    intro x o v h
    have d : 2^(q+1) = 2^q+2^q := by rw [Nat.pow_succ]; omega
    have e := Nat.two_pow_pos q
    rw [bits] at h
    split at h
    · simp at h
    · rcases List.mem_append.1 h with h | h
      · have := ih _ _ _ h; omega
      · have := ih _ _ _ h; omega

/-- Both continuations of words of `l` letters. -/
def both (l : Nat) (c : List Nat) : List Nat := c ++ c.map (2^l + ·)

theorem both_lt {l : Nat} {c : List Nat} (hc : ∀ v ∈ c, v < 2^l) : ∀ v ∈ both l c, v < 2^(l+1) := by
  intro v hv
  have d : 2^(l+1) = 2^l+2^l := by rw [Nat.pow_succ]; omega
  rcases List.mem_append.1 hv with h | h
  · have := hc v h; omega
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 h
    have := hc w hw; omega

theorem both_ok {l t : Nat} {d : Nat → Bool} {c : List Nat} (hc : ∀ v ∈ c, v < 2^l) {u : Nat} (hu : u ∈ c)
    (e : ∀ i, i < l → u.testBit i = d (t+i)) : ∃ v ∈ both l c, ∀ i, i < l+1 → v.testBit i = d (t+i) := by
  have o := Nat.testBit_lt_two_pow (hc u hu)
  cases s : d (t+l) with
  | false =>
    refine ⟨u, List.mem_append_left _ hu, fun i hi => ?_⟩
    by_cases g : i = l
    · rw [g, o, s]
    · exact e i (by omega)
  | true =>
    refine ⟨2^l+u, List.mem_append_right _ (List.mem_map.2 ⟨u, hu, rfl⟩), fun i hi => ?_⟩
    by_cases g : i = l
    · rw [g, Nat.testBit_two_pow_add_eq, o, s]; rfl
    · rw [Nat.testBit_two_pow_add_gt (by omega)]; exact e i (by omega)

/-- The window at time `i` inside a word of `q+i` letters, every letter in its place. -/
def turn (q i u : Nat) : Nat := u >>> q ||| (u % 2^q) >>> i <<< i

theorem turn_ok {q i m u : Nat} {d : Nat → Bool} (hi : i ≤ q) (hu : u < 2^(q+i))
    (e : ∀ j, j < q+i → u.testBit j = d (q*m+j)) : Window q d (i+q*m) (turn q i u) := by
  have r (x : Nat) : (turn q i u).testBit x = (u.testBit (q+x) || decide (i ≤ x) && (decide (x < q) && u.testBit x)) := by
    rw [turn, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      Nat.testBit_mod_two_pow]
    by_cases c : i ≤ x
    · rw [show i+(x-i) = x by omega]
    · simp [c]
  have o (x : Nat) (h : i ≤ x) : u.testBit (q+x) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hu (Nat.pow_le_pow_right (by omega) (by omega)))
  refine ⟨Nat.lt_pow_two_of_testBit _ fun x hx => ?_, fun j hj => ?_⟩
  · rw [r, o x (by omega)]; simp [show ¬ x < q by omega]
  · rw [show i+q*m+j = q*m+(i+j) by omega, Nat.mul_add_mod, ← e (i+j) (by omega)]
    by_cases c : i+j < q
    · rw [Nat.mod_eq_of_lt c, r, o _ (by omega)]; simp [c]
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), r, show q+(i+j-q) = i+j by omega]
      simp [show ¬ i ≤ i+j-q by omega]

/-- `k` letters more, while lane `p` stays black for `k` ticks and `f` ticks after that. -/
def early (p f : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, c => c
  | k+1, i, c => early p f k (i+1)
      ((both (p/2+1+i) c).filter fun u => (future p (k+f) (i+1)).testBit (turn (p/2+1) (i+1) u))

theorem early_ok {p f m : Nat} {d : Nat → Bool} (hp : 0 < p) (b : ∀ t, ln d p t = true) : ∀ k i c,
    i+k ≤ p/2+1 → (∀ v ∈ c, v < 2^(p/2+1+i)) → ∀ u ∈ c, (∀ j, j < p/2+1+i → u.testBit j = d ((p/2+1)*m+j)) →
    (∀ v ∈ early p f k i c, v < 2^(p/2+1+(i+k))) ∧
    ∃ v ∈ early p f k i c, ∀ j, j < p/2+1+(i+k) → v.testBit j = d ((p/2+1)*m+j) := by
  intro k
  induction k with
  | zero => intro i c _ hc u hu e; exact ⟨hc, u, hu, e⟩
  | succ k ih =>
    intro i c hi hc u hu e
    obtain ⟨v, hv, ev⟩ := both_ok hc hu e
    have l := both_lt hc
    have := ih (i+1) ((both (p/2+1+i) c).filter fun u => (future p (k+f) (i+1)).testBit (turn (p/2+1) (i+1) u))
      (by omega) (fun v hv => l v (List.mem_filter.1 hv).1) v
      (List.mem_filter.2 ⟨hv, future_ok hp b m _ _ _ (turn_ok (by omega) (l v hv) ev)⟩) ev
    rwa [show i+1+k = i+(k+1) by omega] at this

/-- Keep the words whose bit `a` is black in `x` and whose letter `l` is bit `b` in `y`. -/
def sift (a b l : Nat) : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | u :: c, x, y =>
    if x.testBit a && y.testBit b == u.testBit l then u :: sift a b l c (x >>> 64) (y >>> 64)
    else sift a b l c (x >>> 64) (y >>> 64)

theorem sift_ok (a b l : Nat) : ∀ c x y z u, c[z]? = some u → x.testBit (z*64+a) = true →
    y.testBit (z*64+b) = u.testBit l → u ∈ sift a b l c x y := by
  intro c
  induction c with
  | nil => intro x y z u e; simp at e
  | cons v c ih =>
    intro x y z u e hx hy
    rw [sift]
    cases z with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at e
      subst e
      simp only [Nat.zero_mul, Nat.zero_add] at hx hy
      rw [ite_eq_left (by rw [hx, hy]; simp)]
      simp
    | succ z =>
      have := ih (x >>> 64) (y >>> 64) z u (by simpa using e)
        (by rw [Nat.testBit_shiftRight, show 64+(z*64+a) = (z+1)*64+a by omega]; exact hx)
        (by rw [Nat.testBit_shiftRight, show 64+(z*64+b) = (z+1)*64+b by omega]; exact hy)
      split
      · exact List.mem_cons_of_mem _ this
      · exact this

theorem sift_sub (a b l : Nat) : ∀ c x y v, v ∈ sift a b l c x y → v ∈ c := by
  intro c
  induction c with
  | nil => intro x y v h; simp [sift] at h
  | cons w c ih =>
    intro x y v h
    rw [sift] at h
    split at h
    · rcases List.mem_cons.1 h with h | h
      · simp [h]
      · exact List.mem_cons_of_mem _ (ih _ _ _ h)
    · exact List.mem_cons_of_mem _ (ih _ _ _ h)

/-- One letter more, from `p` letters on: lane `p` is black, and lane `p+1` spells the word again, `p` letters later. -/
def longer (p l : Nat) (c : List Nat) : List Nat :=
  sift (l-p/2) (l-p) l (both l c) (rows 1 (pack 64 (both l c)) (p-1)).1 (rows 1 (pack 64 (both l c)) (p-1)).2

def search (p : Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, c => c
  | n+1, l, c => search p n (l+1) (longer p l c)

theorem longer_ok {p l t : Nat} {d : Nat → Bool} {c : List Nat} (hp : 0 < p) (hl : p ≤ l) (h64 : l+1 ≤ 64)
    (b : ∀ t, ln d p t = true ∧ ln d (p+1) t = d (t+p)) (hc : ∀ v ∈ c, v < 2^l) {u : Nat} (hu : u ∈ c)
    (e : ∀ i, i < l → u.testBit i = d (t+i)) :
    (∀ v ∈ longer p l c, v < 2^(l+1)) ∧ ∃ v ∈ longer p l c, ∀ i, i < l+1 → v.testBit i = d (t+i) := by
  have bd := both_lt hc
  refine ⟨fun v hv => bd v (sift_sub _ _ _ _ _ _ _ hv), ?_⟩
  obtain ⟨v, hv, ev⟩ := both_ok hc hu e
  refine ⟨v, ?_, ev⟩
  obtain ⟨z, hz⟩ := List.getElem?_of_mem hv
  have pk (i : Nat) (hi : i < 64) : (pack 64 (both l c)).testBit (z*64+i) = v.testBit i :=
    pack_ok 64 _ (fun x hx => Nat.lt_of_lt_of_le (bd x hx) (Nat.pow_le_pow_right (by omega) h64)) z v hz i hi
  obtain ⟨p, rfl⟩ : ∃ k, p = k+1 := ⟨p-1, by omega⟩
  have rd (k a s : Nat) (g : a+(k+1)/2 ≤ l+1) (f : s = t+a) :
      ln (fun j => (pack 64 (both l c)).testBit (j*1+0)) k (z*64+a) = ln d k s := by
    refine ln_local _ _ _ _ _ fun i hi => ?_
    simp only [Nat.mul_one, Nat.add_zero]
    rw [show z*64+a+i = z*64+(a+i) by omega, pk _ (by omega), ev _ (by omega), f, Nat.add_assoc]
  have r (i : Nat) := rows_ok 1 (pack 64 (both l c)) 0 p i
  simp only [Nat.mul_one, Nat.add_zero] at r rd
  refine sift_ok _ _ _ _ _ _ z v hz ?_ ?_
  · rw [Nat.add_sub_cancel, (r _).1, rd _ _ _ (by omega) rfl]
    exact (b _).1
  · rw [Nat.add_sub_cancel, (r _).2, rd (p+2) _ (t+(l-(p+1))) (by omega) rfl, (b _).2, ev l (by omega)]
    congr 1; omega

theorem search_ok {p t : Nat} {d : Nat → Bool} (hp : 0 < p)
    (b : ∀ t, ln d p t = true ∧ ln d (p+1) t = d (t+p)) : ∀ n l c, p ≤ l → l+n ≤ 64 → (∀ v ∈ c, v < 2^l) →
    ∀ u ∈ c, (∀ i, i < l → u.testBit i = d (t+i)) →
    ∃ v ∈ search p n l c, ∀ i, i < l+n → v.testBit i = d (t+i) := by
  intro n
  induction n with
  | zero => intro l c _ _ _ u hu e; exact ⟨u, hu, e⟩
  | succ n ih =>
    intro l c hl h64 hc u hu e
    obtain ⟨a, v, hv, ev⟩ := longer_ok hp hl (by omega) b hc hu e
    obtain ⟨w, hw, ew⟩ := ih (l+1) _ (by omega) (by omega) a v hv ev
    exact ⟨w, hw, fun i hi => ew i (by omega)⟩

/-- Work through a list, 32 at a time. -/
def groups (f : List Nat → Bool) : Nat → List Nat → Bool
  | 0, l => l.isEmpty
  | n+1, l => l.isEmpty || (f (l.take 32) && groups f n (l.drop 32))

theorem groups_ok (f : List Nat → Bool) : ∀ n l, groups f n l = true →
    ∀ u ∈ l, ∃ c, u ∈ c ∧ (∀ v ∈ c, v ∈ l) ∧ f c = true := by
  intro n
  induction n with
  | zero => intro l h u hu; simp [groups] at h; simp [h] at hu
  | succ n ih =>
    intro l h u hu
    rw [groups, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · simp at h; simp [h] at hu
    · rw [← List.take_append_drop 32 l] at hu
      rcases List.mem_append.1 hu with g | g
      · exact ⟨_, g, fun v hv => List.mem_of_mem_take hv, h.1⟩
      · obtain ⟨c, a, b, e⟩ := ih _ h.2 u g
        exact ⟨c, a, fun v hv => List.mem_of_mem_drop (b v hv), e⟩

/-- Every word that returns after `p` lanes is `good`, `n` letters after a window with a long past. -/
def settled (p f n : Nat) (good : Nat → Bool) : Bool :=
  groups (fun c => (search p n p (early p f (p-(p/2+1)) 0 c)).all good) 128
    (bits (p/2+1) (past p (8*(p/2+1))) 0)

theorem settled_ok {p f n : Nat} {good : Nat → Bool} (h : settled p f n good = true) (hp : 1 < p)
    (hn : p+n ≤ 64) {d : Nat → Bool} (b : ∀ t, ln d p t = true ∧ ln d (p+1) t = d (t+p)) (m : Nat) :
    ∃ u, good u = true ∧ ∀ i, i < p+n → u.testBit i = d ((p/2+1)*(8+m)+i) := by
  obtain ⟨w, hw⟩ := window_exists (show 0 < p/2+1 by omega) d ((p/2+1)*(8+m))
  have e : (p/2+1)*(8+m) = 8*(p/2+1)+(p/2+1)*m := by rw [Nat.mul_add, Nat.mul_comm _ 8]
  have k := bits_ok (p/2+1) _ 0 w
    (past_ok (by omega) (fun t => (b t).1) m _ w (by rw [← e]; exact hw)) hw.1
  rw [Nat.zero_add] at k
  obtain ⟨c, hc, sub, g⟩ := groups_ok _ _ _ h w k
  obtain ⟨l, v, hv, ev⟩ := early_ok (f := f) (m := 8+m) (by omega) (fun t => (b t).1) (p-(p/2+1)) 0 c (by omega)
    (fun v hv => by simpa using bits_lt _ _ _ v (sub v hv)) w hc (fun i hi => by
      have := hw.2 i hi
      rwa [Nat.mul_add_mod, Nat.mod_eq_of_lt hi] at this)
  rw [show p/2+1+(0+(p-(p/2+1))) = p by omega] at l ev
  obtain ⟨v, hv, ev⟩ := search_ok (by omega) b n p _ (by omega) hn l v hv ev
  exact ⟨v, List.all_eq_true.1 g v hv, ev⟩

theorem excluded {p : Nat} (l : 18 ≤ p) (u : p ≤ 35) (ne : p ≠ 28) {d : Nat → Bool}
    (h : ∀ t, ln d p t = true ∧ ln d (p+1) t = d (t+p)) : False := by
  have k (f : Nat) (e : settled p f 18 (fun _ => false) = true) : False := by
    obtain ⟨u, g, -⟩ := settled_ok e (by omega) (by omega) h 0
    simp at g
  have o : p = 18 ∨ p = 19 ∨ p = 20 ∨ p = 21 ∨ p = 22 ∨ p = 23 ∨ p = 24 ∨ p = 25 ∨ p = 26 ∨
      p = 27 ∨ p = 29 ∨ p = 30 ∨ p = 31 ∨ p = 32 ∨ p = 33 ∨ p = 34 ∨ p = 35 := by omega
  rcases o with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact k 16 (by decide +kernel)
  · exact k 16 (by decide +kernel)
  · exact k 16 (by decide +kernel)
  · exact k 16 (by decide +kernel)
  · exact k 16 (by decide +kernel)
  · exact k 16 (by decide +kernel)
  · exact k 16 (by decide +kernel)
  · exact k 16 (by decide +kernel)
  · exact k 16 (by decide +kernel)
  · exact k 16 (by decide +kernel)
  · exact k 16 (by decide +kernel)
  · exact k 16 (by decide +kernel)
  · exact k 16 (by decide +kernel)
  · exact k 32 (by decide +kernel)
  · exact k 16 (by decide +kernel)
  · exact k 16 (by decide +kernel)
  · exact k 16 (by decide +kernel)

/-! ### The survivor
At 28 the lane outside the black cell may read black, black, black, white for ever. The wall refuses it. -/

def isStay (u : Nat) : Bool :=
  (List.range 4).any fun r => (List.range 60).all fun i => u.testBit i == decide ((i+r)%4 ≠ 0)

theorem survivor {d : Nat → Bool} (h : ∀ t, ln d 28 t = true ∧ ln d 29 t = d (t+28)) :
    ∃ r, ∀ t, 120 ≤ t → d t = decide ((t+r)%4 ≠ 0) := by
  have tile (m : Nat) : ∃ r, ∀ i, i < 60 → d (15*(8+m)+i) = decide ((i+r)%4 ≠ 0) := by
    obtain ⟨u, g, e⟩ := settled_ok (p := 28) (f := 16) (n := 32) (good := isStay) (by decide +kernel)
      (by omega) (by omega) h m
    simp only [isStay, List.any_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at g
    obtain ⟨r, -, g⟩ := g
    exact ⟨r, fun i hi => by rw [← g i hi]; exact (e i hi).symm⟩
  have four : ∀ t, 120 ≤ t → d (t+4) = d t := by
    intro t ht
    obtain ⟨r, e⟩ := tile ((t-120)/15)
    have a := e ((t-120)%15) (by omega)
    have b := e ((t-120)%15+4) (by omega)
    rw [show 15*(8+(t-120)/15)+(t-120)%15 = t by omega] at a
    rw [show 15*(8+(t-120)/15)+((t-120)%15+4) = t+4 by omega] at b
    rw [a, b, show (t-120)%15+4+r = (t-120)%15+r+4 by omega, Nat.add_mod_right]
  obtain ⟨r, e⟩ := tile 0
  refine ⟨r, fun t ht => ?_⟩
  rw [same_phase four ht (u := 15*(8+0)+(t-120)%4) (by omega) (by omega), e _ (by omega),
    show ((t-120)%4+r)%4 = (t+r)%4 by omega]

/-- The survivor's 28 lanes, four ticks each. -/
def lanes28 : List Nat :=
  [15,14,0,9,9,5,1, 15,7,0,12,12,10,8, 15,11,0,6,6,5,4, 15,13,0,3,3,10,2]

def stay (k t : Nat) : Bool := (lanes28.getD (k%28) 0).testBit (t%4)

theorem stay_congr {k k' t t' : Nat} (a : k%28 = k'%28) (b : t%4 = t'%4) : stay k t = stay k' t' := by
  rw [stay, stay, a, b]

theorem stay_ln (k : Nat) : ∀ t, ln (fun i => decide (i%4 ≠ 0)) k t = stay k t ∧
    ln (fun i => decide (i%4 ≠ 0)) (k+1) t = stay (k+1) t := by
  have c : ∀ k, k < 28 → ∀ t, t < 4 → stay (k+2) t = xor (stay k (t+1)) (stay k t || stay (k+1) t) := by
    decide +kernel
  have z : ∀ t, t < 4 → stay 0 t = true ∧ stay 1 t = decide (t%4 ≠ 0) := by decide +kernel
  induction k with
  | zero =>
    intro t
    have := z (t%4) (by omega)
    rw [Nat.mod_mod] at this
    rw [stay_congr (k := 0) rfl (Nat.mod_mod t 4).symm, stay_congr (k := 0+1) rfl (Nat.mod_mod t 4).symm]
    exact ⟨this.1.symm, this.2.symm⟩
  | succ k ih =>
    intro t
    refine ⟨(ih t).2, ?_⟩
    rw [show k+1+1 = k+2 by omega, ln_step, (ih _).1, (ih t).1, (ih t).2,
      stay_congr (k := k+2) (k' := k%28+2) (t' := t%4) (by omega) (by omega),
      stay_congr (k := k) (t := t+1) (k' := k%28) (t' := t%4+1) (by omega) (by omega),
      stay_congr (k := k) (t := t) (k' := k%28) (t' := t%4) (by omega) (by omega),
      stay_congr (k := k+1) (k' := k%28+1) (t' := t%4) (by omega) (by omega),
      c (k%28) (by omega) (t%4) (by omega)]

/-- The same pattern by columns: it repeats after 28 columns and after 28 ticks. -/
def keep (j t : Nat) : Bool := stay (j+27*t) t

/-- Columns `u`, `v` are known and `x`, `y` run beside them; the next column takes values from `zs`. Every way to go
    on breaks the rule in column `u`, or has `x = want` at time `m`. -/
def refute (u v : Nat → Bool) (zs : List Bool) (m : Nat) (want : Bool) : Nat → Nat → Bool → Bool → Bool
  | 0, _, _, _ => false
  | f+1, t, x, y => u (t+1) != rule (v t) (u t) x || (t == m && x == want) ||
      zs.all fun z => refute u v zs m want f (t+1) (rule (u t) x y) (rule x y z)

theorem refute_ok {u v x y z : Nat → Bool} {zs : List Bool} {m : Nat} {want : Bool}
    (hu : ∀ t, u (t+1) = rule (v t) (u t) (x t)) (hx : ∀ t, x (t+1) = rule (u t) (x t) (y t))
    (hy : ∀ t, y (t+1) = rule (x t) (y t) (z t)) (hz : ∀ t, z t ∈ zs) :
    ∀ f t, refute u v zs m want f t (x t) (y t) = true → x m = want := by
  intro f
  induction f with
  | zero => intro t h; simp [refute] at h
  | succ f ih =>
    intro t h
    rw [refute, hu t, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · rw [← eq_of_beq h.1]; exact eq_of_beq h.2
    · refine ih (t+1) ?_
      rw [hx, hy]
      exact List.all_eq_true.1 h _ (hz t)

theorem col_rule (s : History) (j t : Nat) :
    col s (j+1) (t+1) = rule (col s (j+2) t) (col s (j+1) t) (col s j t) := by
  rw [show col s (j+2) t = xor (col s (j+1) (t+1)) (col s (j+1) t || col s j t) from rfl, rule]
  simp

theorem no_survivor {n : Nat} {s : History} (h : Growth n s) {T c : Nat}
    (a : ∀ t, T ≤ t → tip s (t+28) = tip s t)
    (b : ∀ t, T ≤ t → (!(added n s t)) = decide ((t+c)%4 ≠ 0)) : False := by
  have near : ∀ J, J < 28 → ∀ S, S < 4 → ∀ x y, refute (fun i => keep (J+1) (S+i)) (fun i => keep (J+2) (S+i))
      [false,true] 2 (keep J (S+2)) 7 0 x y = true := by decide +kernel
  have last : ∀ J, J < 28 → ∀ S, S < 4 → ∀ w x y, refute (fun i => keep J (S+i)) (fun i => keep (J+1) (S+i))
      [true] 99 w 14 0 x y = true := by decide +kernel
  have per (j t : Nat) (ht : T ≤ t) : col s j (t+28) = col s j t :=
    copy_col s j t 28 fun i l _ => a i (by omega)
  let A := c+27*n
  let ok (j : Nat) : Prop := ∀ t, T ≤ t → col s j t = keep (j+A) (t+c)
  have far (j : Nat) (hj : n+T+28 ≤ j) : ok j := by
    intro t ht
    obtain ⟨u, hu, hu', e⟩ : ∃ u, T ≤ u ∧ u < T+28 ∧ t%28 = u%28 := ⟨T+(t-T)%28, by omega, by omega, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, j = n+u+k := ⟨j-n-u, by omega⟩
    rw [same_phase (per _) ht hu e]
    refine (lane_ln h k u).trans ?_
    rw [ln_local _ (fun i => decide (i%4 ≠ 0)) k u (u+c) fun i _ => by
      rw [b (u+i) (by omega), show u+i+c = u+c+i by omega], (stay_ln k _).1]
    exact stay_congr (by simp only [A]; omega) (by omega)
  have step (i : Nat) (p : ok (i+3)) (q : ok (i+4)) : ok (i+2) := by
    intro t ht
    let N := t+26+c
    let J := (i+2+A+24*(N/4))%28
    have eu (r : Nat) : col s (i+3) (t+26+r) = keep (J+1) (N%4+r) := by
      rw [p _ (by omega)]; exact stay_congr (by simp only [J, N]; omega) (by simp only [N]; omega)
    have ev (r : Nat) : col s (i+4) (t+26+r) = keep (J+2) (N%4+r) := by
      rw [q _ (by omega)]; exact stay_congr (by simp only [J, N]; omega) (by simp only [N]; omega)
    have := refute_ok (u := fun r => keep (J+1) (N%4+r)) (v := fun r => keep (J+2) (N%4+r))
      (x := fun r => col s (i+2) (t+26+r)) (y := fun r => col s (i+1) (t+26+r)) (z := fun r => col s i (t+26+r))
      (fun r => by simp only [← eu, ← ev]; exact col_rule s (i+2) (t+26+r))
      (fun r => by simp only [← eu]; exact col_rule s (i+1) (t+26+r))
      (fun r => col_rule s i (t+26+r)) (fun r => by simp)
      7 0 (near J (Nat.mod_lt _ (by omega)) (N%4) (Nat.mod_lt _ (by omega)) _ _)
    rw [← per _ t ht, show t+28 = t+26+2 by omega, this]
    exact stay_congr (by simp only [J, N]; omega) (by simp only [N]; omega)
  have down : ∀ k j, j+k = n+T+28 → 2 ≤ j → ok j ∧ ok (j+1) := by
    intro k
    induction k with
    | zero => intro j e _; exact ⟨far j (by omega), far (j+1) (by omega)⟩
    | succ k ih =>
      intro j e l
      have := ih (j+1) (by omega) (by omega)
      obtain ⟨i, rfl⟩ : ∃ i, j = i+2 := ⟨j-2, by omega⟩
      exact ⟨step i this.1 this.2, this.1⟩
  have two := down (n+T+26) 2 (by omega) (by omega)
  let N := T+c
  let J := (2+A+24*(N/4))%28
  have eu (r : Nat) : col s 2 (T+r) = keep J (N%4+r) := by
    rw [two.1 _ (by omega)]; exact stay_congr (by simp only [J, N]; omega) (by simp only [N]; omega)
  have ev (r : Nat) : col s 3 (T+r) = keep (J+1) (N%4+r) := by
    rw [two.2 _ (by omega)]; exact stay_congr (by simp only [J, N]; omega) (by simp only [N]; omega)
  have fin (w : Bool) : col s 1 (T+99) = w :=
    refute_ok (u := fun r => keep J (N%4+r)) (v := fun r => keep (J+1) (N%4+r))
      (x := fun r => col s 1 (T+r)) (y := fun r => col s 0 (T+r)) (z := fun _ => true)
      (fun r => by simp only [← eu, ← ev]; exact col_rule s 1 (T+r))
      (fun r => by simp only [← eu]; exact col_rule s 0 (T+r))
      (fun r => by
        show tip s (T+(r+1)) = rule (!(tip s (T+r+1))) (tip s (T+r)) true
        rw [rule, Nat.add_assoc]; simp) (fun r => by simp)
      14 0 (last J (Nat.mod_lt _ (by omega)) (N%4) (Nat.mod_lt _ (by omega)) w _ _)
  exact absurd ((fin true).symm.trans (fin false)) (by decide)

/-- Lanes that close after `p < 36` lanes, and after every multiple of `p`. -/
theorem short_lanes {d : Nat → Bool} {p U : Nat} (hp : 0 < p) (l : p < 36)
    (e : ∀ k t, U ≤ t → ln d (k*p) t = true ∧ ln d (k*p+1) t = d (t+k*p)) :
    (p = 14 ∨ p = 28) ∧ ∃ r, ∀ t, U+120 ≤ t → d t = decide ((t+r)%4 ≠ 0) := by
  let D := fun i => d (U+i)
  have e (k t : Nat) : ln D (k*p) t = true ∧ ln D (k*p+1) t = D (t+k*p) := by
    have g (k : Nat) : ln D k t = ln d k (U+t) := ln_local _ _ _ _ _ fun i _ => by simp only [D, Nat.add_assoc]
    rw [g, g]
    simpa only [D, Nat.add_assoc] using e k (U+t) (by omega)
  have c : p = 14 ∨ p = 28 := by
    refine Decidable.byContradiction fun c => ?_
    obtain ⟨k, -, x, y, z⟩ : ∃ k, k < 19 ∧ 18 ≤ k*p ∧ k*p ≤ 35 ∧ k*p ≠ 28 := by
      have : ∀ p, p < 36 → 0 < p → ¬ (p = 14 ∨ p = 28) → ∃ k, k < 19 ∧ 18 ≤ k*p ∧ k*p ≤ 35 ∧ k*p ≠ 28 := by
        decide +kernel
      exact this p l hp c
    exact excluded x y z (e k)
  have e28 : ∀ t, ln D 28 t = true ∧ ln D 29 t = D (t+28) := by
    rcases c with rfl | rfl
    · exact e 2
    · exact e 1
  obtain ⟨r, hr⟩ := survivor e28
  refine ⟨c, r+3*U, fun t ht => ?_⟩
  have := hr (t-U) (by omega)
  simp only [D] at this
  rwa [show U+(t-U) = t by omega, show (t-U+r)%4 = (t+(r+3*U))%4 by omega] at this

/-- **Two neighbours below period 36.** Beside any right side, two neighbouring columns that both repeat every `p < 36`
    ticks have `p = 14` or `p = 28`, and the diagonal outside the black one reads black, black, black, white for ever. -/
theorem outside_short {c a : Int} {x : Nat → Int → Bool} (hx : LeftOf c x) {p S T : Nat} (hp : 0 < p) (l : p < 36)
    (e : ∀ t, S ≤ t → x (t+p) c = x t c) (e' : ∀ t, S ≤ t → x (t+p) (c-1) = x t (c-1))
    (black : ∀ t : Nat, T ≤ t → x t (a-t) = true) :
    (p = 14 ∨ p = 28) ∧ ∃ r V : Nat, ∀ t : Nat, V ≤ t → x t (a-t-1) = decide ((t+r)%4 ≠ 0) :=
  have ⟨c, r, h⟩ := short_lanes hp l (closes_out hx e e' black)
  ⟨c, r, _, h⟩

/-- **Beside a black wall nothing repeats faster than every 36 ticks**, whatever cells are added. -/
theorem least {n : Nat} {s : History} (h : Growth n s) {T p : Nat} (hp : 0 < p)
    (a : ∀ t, T ≤ t → tip s (t+p) = tip s t) : 36 ≤ p := by
  refine Nat.le_of_not_lt fun l => ?_
  obtain ⟨c, r, hr⟩ := short_lanes hp l fun k t ht => closes h (mul_period a k) t ht
  have a' : ∀ t, T ≤ t → tip s (t+28) = tip s t := by
    rcases c with rfl | rfl
    · exact mul_period a 2
    · exact a
  exact no_survivor h (T := T+120) (c := r) (fun t ht => a' t (by omega)) hr

/-! ### Thirty-six ticks are enough -/

/-- Columns `j-1` and `j` for 36 ticks, one bit for a tick. Column `-1` is the wall. -/
def gem : Nat → Nat × Nat
  | 0 => (2^36-1, 6899552450)
  | j+1 => ((gem j).2, ((gem j).2/2 + (gem j).2%2*2^35) ^^^ ((gem j).2 ||| (gem j).1))

/-- The crystal. Its columns repeat every 36 cells from the fifteenth on, and every 36 ticks. -/
def crystal : History := fun t j => (gem (if j < 15 then j else 15+(j-15)%36)).2.testBit (t%36)

private theorem crystal_congr {t t' j j' : Nat} (a : t%36 = t'%36)
    (b : j = j' ∨ 15 ≤ j ∧ 15 ≤ j' ∧ (j-15)%36 = (j'-15)%36) : crystal t j = crystal t' j' := by
  rcases b with rfl | ⟨x, y, z⟩
  · rw [crystal, crystal, a]
  · rw [crystal, crystal, a, ite_eq_right (by omega), ite_eq_right (by omega), z]

/-- **Black, white, white, black, white, white, ...** From the right 15 cells these additions make the last cell repeat
    every 36 ticks. -/
theorem crystal_ok : Growth 15 crystal ∧ (∀ t, tip crystal (t+36) = tip crystal t) ∧
    ∀ t, added 15 crystal t = decide (t%3 = 0) := by
  have st : ∀ j, j < 52 → ∀ t, t < 36 → crystal (t+1) j =
      rule (crystal t (j+1)) (crystal t j) (if j=0 then true else crystal t (j-1)) := by decide +kernel
  have en : ∀ t, t < 36 → crystal t (15+t) = true ∧ crystal (t+1) (15+t) = decide (t%3 = 0) := by decide +kernel
  refine ⟨⟨by omega, fun t => ?_, fun t j _ => ?_⟩, fun t => crystal_congr (by omega) (.inl rfl), fun t => ?_⟩
  · rw [← (en (t%36) (by omega)).1]
    exact crystal_congr (by omega) (by omega)
  · obtain ⟨r, hr, z, e⟩ : ∃ r, r < 52 ∧ (r = 0 ↔ j = 0) ∧ (r = j ∨ 16 ≤ r ∧ 16 ≤ j ∧ (j-16)%36 = (r-16)%36) := by
      by_cases c : j < 52
      · exact ⟨j, c, Iff.rfl, .inl rfl⟩
      · exact ⟨16+(j-16)%36, by omega, by omega, by omega⟩
    have q := st r hr (t%36) (by omega)
    rw [crystal_congr (t' := t+1) (j' := j) (by omega) (by omega),
      crystal_congr (t := t%36) (j := r+1) (t' := t) (j' := j+1) (by omega) (by omega),
      crystal_congr (t := t%36) (j := r) (t' := t) (j' := j) (by omega) (by omega)] at q
    rw [q]
    by_cases c : j = 0
    · rw [ite_eq_left c, ite_eq_left (z.2 c)]
    · rw [ite_eq_right c, ite_eq_right (fun h => c (z.1 h)),
        crystal_congr (t := t%36) (j := r-1) (t' := t) (j' := j-1) (by omega) (by omega)]
  · rw [show decide (t%3 = 0) = decide (t%36%3 = 0) by rw [Nat.mod_mod_of_dvd t (by decide)],
      ← (en (t%36) (by omega)).2]
    exact crystal_congr (by omega) (by omega)

end Ruliology.CellularAutomata.Rule30Hearing
