import Growth

/-!
# Convergence of the discounted sum of signed damage

The finite estimate `discount96` is the main step of `discount.md`. The
second half proves `convergence_iff`, `absolute_iff` and `sum_recovers`.
All statements use integer arithmetic. `Converges` is the Cauchy criterion
with denominators cleared. `Summable` bounds nonnegative partial sums.
-/

namespace DamagePyramid.Discount
open Ruliology.CellularAutomata
abbrev Row := Nat → Bool

/-! ## The clock at the front -/

/-- Four consecutive colours from the front toward the east. -/
structure Window where
  f : Bool
  e : Bool
  s : Bool
  t : Bool

def window (a : Row) (k : Nat) : Window :=
  ⟨a k, prev a k, prev (prev a) k, prev (prev (prev a)) k⟩

def east (x y : Window) : Bool := if x.f then y.e else x.e

/-- One plus the potential in the note. The shift avoids negative values. -/
def weight (w b : Window) : Nat := 1 + w.s.toNat + 2 * b.e.toNat - b.s.toNat

def pot (x y : Window) : Nat := if x.f then weight y x else weight x y

theorem pot_le (x y : Window) : pot x y ≤ 4 := by
  have hw (a b : Window) : weight a b ≤ 4 := by
    unfold weight
    cases a.s <;> cases b.e <;> cases b.s <;> decide
  unfold pot
  split <;> apply hw

def Quiet (x y : Window) : Prop :=
  hole x.f x.e x.s = hole y.f y.e y.s ∧ hole x.e x.s x.t = hole y.e y.s y.t

private def adv (x : Window) : Window :=
  ⟨x.f, Rule30Jen.rule false x.f x.e, Rule30Jen.rule x.f x.e x.s, Rule30Jen.rule x.e x.s x.t⟩

private def held (x : Window) : Window :=
  ⟨Rule30Jen.rule true x.f x.e, Rule30Jen.rule x.f x.e x.s, Rule30Jen.rule x.e x.s x.t,
    false⟩

/-- For an advance only the low-neighbour branch needs a potential update. -/
private theorem adv_clock (x y : Window) :
    x.f ≠ y.f → Quiet x y → Quiet (adv x) (adv y) →
    east (adv x) (adv y) = east x y ∧
    (east x y = false → pot (adv x) (adv y) = pot x y + 1) := by
  suffices ∀ a b c d e f g h : Bool, a ≠ e →
      Quiet ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ → Quiet (adv ⟨a,b,c,d⟩) (adv ⟨e,f,g,h⟩) →
      east (adv ⟨a,b,c,d⟩) (adv ⟨e,f,g,h⟩) = east ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ ∧
      (east ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ = false →
        pot (adv ⟨a,b,c,d⟩) (adv ⟨e,f,g,h⟩) = pot ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ + 1) by
    exact this x.f x.e x.s x.t y.f y.e y.s y.t
  unfold Quiet
  decide

private def First (x y : Window) : Prop := hole x.f x.e x.s = hole y.f y.e y.s

/-- After a hold only the front mark enters this law. The placeholder at
position three in `held` never occurs in the projection. -/
private theorem hold_clock (x y : Window) :
    x.f ≠ y.f → Quiet x y → First (held x) (held y) → east x y = false →
    east (held x) (held y) = false → pot x y = pot (held x) (held y) + 1 := by
  suffices ∀ a b c d e f g h : Bool, a ≠ e → Quiet ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ →
      First (held ⟨a,b,c,d⟩) (held ⟨e,f,g,h⟩) → east ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ = false →
      east (held ⟨a,b,c,d⟩) (held ⟨e,f,g,h⟩) = false →
      pot ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ = pot (held ⟨a,b,c,d⟩) (held ⟨e,f,g,h⟩) + 1 by
    exact this x.f x.e x.s x.t y.f y.e y.s y.t
  unfold Quiet First
  decide

private theorem child_prev (a : Row) (k : Nat) :
    prev (child a) k = Rule30Jen.rule (prev a k) (prev (prev a) k) (prev (prev (prev a)) k) := by
  cases k <;> rfl

private theorem adv_window (a : Row) (k : Nat) (hc : a (k+1) = false) (hu : a (k+2) = false) :
    window (child a) (k+2) = adv (window a k) := by
  change Window.mk (child a (k+2)) (child a (k+1)) (child a k) (prev (child a) k) = _
  rw [child_two, child_one, child_prev, hc, hu]
  simp [window, adv, child, Rule30Jen.rule]

private theorem held_window (a : Row) (k : Nat) (hc : a (k+1) = true) :
    window (child a) (k+1) =
      { held (window a k) with t := prev (prev (child a)) k } := by
  change Window.mk (child a (k+1)) (child a k) (prev (child a) k) (prev (prev (child a)) k) = _
  rw [child_one, child_prev, hc]
  rfl

/-! ## A leading mismatch with no cancellation from its neighbour -/

def diff (a b : Row) (n : Nat) := read b n - read a n

private theorem drop_high {a b : Row} {k n : Nat}
    (hk : k < n) (he : ∀ i, k < i → a i = b i) :
    diff a b n = diff a b (k+1) := by
  have h := read_agree_split a b k he (n - k - 1)
  rw [show k + 1 + (n - k - 1) = n by omega] at h
  exact h.trans (read_agree_split a b k he 0).symm

private theorem no_cancel {a b : Row} {k : Nat} (hne : a k ≠ b k)
    (hn : a k ≠ prev a k ∨ b k ≠ prev b k) :
    2^k < 2 * (diff a b (k+1)).natAbs := by
  cases k with
  | zero =>
    change a 0 ≠ b 0 at hne
    simp [diff, read]
    cases ha : a 0 <;> cases hb : b 0 <;> simp_all [bit]
  | succ j =>
    change a (j+1) ≠ a j ∨ b (j+1) ≠ b j at hn
    let z := (bit (b j) - bit (a j)) - 2 * (bit (b (j+1)) - bit (a (j+1)))
    have hz : 2 ≤ z.natAbs := by
      exact (show ∀ x y p q : Bool, x ≠ y → (x ≠ p ∨ y ≠ q) →
          2 ≤ ((bit q - bit p) - 2 * (bit y - bit x)).natAbs by decide) _ _ _ _ hne hn
    have eq : diff a b (j+1+1) = diff a b j + (-2)^j * z := by
      simp only [diff, read, Int.pow_succ, z]
      grind
    have hpow : ((-2 : Int)^j).natAbs = 2^j := by
      rw [Int.natAbs_pow]
      rfl
    have hbig := Nat.mul_le_mul_left (2^j) hz
    rw [eq, Nat.pow_succ]
    have hm : ((-2 : Int)^j * z).natAbs = 2^j * z.natAbs := by
      rw [Int.natAbs_mul, hpow]
    have hsmall : (diff a b j).natAbs < 2^j := by
      unfold diff
      have := diff_lt a b j
      have hc : ((2^j : Nat) : Int) = 2^j := Int.natCast_pow 2 j
      omega
    omega

private theorem mark_neighbour (a : Row) (k : Nat) (h : mark a k = true) :
    mark a k ≠ prev (mark a) k := by
  cases k with
  | zero => simp [mark, hole, prev] at h
  | succ j =>
    rw [h, prev]
    simp [mark, hole, prev] at h ⊢
    simp [h]

/-- Even one mismatch of the 101 masks in the upper digits forces a large
difference. The induction strips off matching digits until the first mismatch. -/
theorem mark_bound (a b : Row) (i : Nat) (hne : mark a i ≠ mark b i) :
    ∀ n, i < n → 2^i < 2 * (diff (mark a) (mark b) n).natAbs := by
  intro n
  induction n with
  | zero => omega
  | succ j ih =>
    intro hij
    by_cases h : mark a j = mark b j
    · have hi : i < j := by
        apply Classical.byContradiction; intro he
        exact hne (by rwa [show i = j by omega])
      specialize ih hi
      unfold diff at *
      rw [read, read, h]
      omega
    · have hu : mark a j = true ∨ mark b j = true := by
        cases ha : mark a j <;> cases hb : mark b j <;> simp_all
      have hn := hu.imp (mark_neighbour a j) (mark_neighbour b j)
      exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i ≤ j))
        (no_cancel h hn)

private theorem quiet_of_small {a b : Row} {k n : Nat} (hk : k < n)
    (h : 4 * (diff (mark a) (mark b) n).natAbs < 2^k) : Quiet (window a k) (window b k) := by
  constructor
  · change mark a k = mark b k
    apply Classical.byContradiction; intro he
    have := mark_bound a b k he n hk
    omega
  · cases k with
    | zero => rfl
    | succ j =>
      change mark a j = mark b j
      apply Classical.byContradiction; intro he
      have := mark_bound a b j he n (by omega)
      rw [Nat.pow_succ] at h
      omega

/-! ## The signed motion lemma -/

private theorem unique_front {a b : Row} {j k : Nat} (h : Front a b j) (g : Front a b k) : j = k := by
  rcases Nat.lt_trichotomy j k with hlt | he | hgt
  · exact (g.2 (h.1 k hlt)).elim
  · exact he
  · exact (h.2 (g.1 j hgt)).elim

/-- Once the white copy has a black neighbour, the next tick is a white
advance and that neighbour remains black. Before then, the potential
accounts for the difference between twice the depth gain and three. -/
def Motion (k l : Nat) (e f : Bool) (p q : Nat) : Prop :=
  (e = true → f = true ∧ l = k+2) ∧
  (e = false → f = false → 2*l + p = 2*k + 3 + q)

private theorem advance_motion {a b : Row} {k : Nat} (hf : Front a b k)
    (hq : Quiet (window a k) (window b k))
    (hr : Quiet (window (child a) (k+2)) (window (child b) (k+2)))
    (hc : a (k+1) = false) (hu : a (k+2) = false) :
    Motion k (k+2) (east (window a k) (window b k))
      (east (window (child a) (k+2)) (window (child b) (k+2)))
      (pot (window a k) (window b k))
      (pot (window (child a) (k+2)) (window (child b) (k+2))) := by
  have hcb := (hf.1 (k+1) (by omega)).symm.trans hc
  have hub := (hf.1 (k+2) (by omega)).symm.trans hu
  rw [adv_window a k hc hu, adv_window b k hcb hub] at hr ⊢
  obtain ⟨he, hp⟩ := adv_clock (window a k) (window b k) hf.2 hq hr
  unfold Motion
  rw [he]
  exact ⟨fun h => ⟨h, rfl⟩, fun h _ => by specialize hp h; omega⟩

private theorem hold_motion {a b : Row} {k : Nat} (hf : Front a b k)
    (hq : Quiet (window a k) (window b k))
    (hr : Quiet (window (child a) (k+1)) (window (child b) (k+1)))
    (hc : a (k+1) = true) (hw : east (window a k) (window b k) = false) :
    Motion k (k+1) (east (window a k) (window b k))
      (east (window (child a) (k+1)) (window (child b) (k+1)))
      (pot (window a k) (window b k))
      (pot (window (child a) (k+1)) (window (child b) (k+1))) := by
  have hcb := (hf.1 (k+1) (by omega)).symm.trans hc
  rw [held_window a k hc, held_window b k hcb] at hr ⊢
  constructor
  · simp [hw]
  · intro _ he
    have hp := hold_clock (window a k) (window b k) hf.2 hq hr.1 hw he
    rw [hp]
    change 2 * (k + 1) + (_ + 1) = 2*k + 3 + pot (held (window a k)) (held (window b k))
    omega

/-- A long retreat contradicts more than doubling in magnitude. -/
private theorem no_long {a b : Row} {k l n : Nat}
    (hk : k < n) (hl : l < n+2) (hf : Front a b k) (hg : Front (child a) (child b) l)
    (hsize : 2 * (diff a b n).natAbs < (diff (child a) (child b) (n+2)).natAbs)
    (hw : east (window a k) (window b k) = true)
    (he : ∀ i, k ≤ i → child a i = child b i) : False := by
  have hne : a k ≠ prev a k ∨ b k ≠ prev b k := by
    have := hf.2
    unfold east window at hw
    cases ha : a k <;> cases hb : b k <;> simp_all
  have ht := no_cancel hf.2 hne
  rw [drop_high hk hf.1] at hsize
  have hlt : l < k := Nat.lt_of_not_ge (fun h => hg.2 (he l h))
  have hi := Nat.pow_le_pow_right (by decide : 0 < 2) (show l+1 ≤ k by omega)
  have hu : (diff (child a) (child b) (n+2)).natAbs < 2^(l+1) := one_row_bound hl hg
  omega

theorem motion {a b : Row} {k l n : Nat}
    (hk : k < n) (hl : l < n+2) (hf : Front a b k) (hg : Front (child a) (child b) l)
    (hsize : 2 * (diff a b n).natAbs < (diff (child a) (child b) (n+2)).natAbs)
    (hs : 0 < diff (child a) (child b) (n+2) ↔ 0 < diff a b n)
    (hq : Quiet (window a k) (window b k))
    (hr : Quiet (window (child a) l) (window (child b) l)) :
    Motion k l (east (window a k) (window b k))
      (east (window (child a) l) (window (child b) l))
      (pot (window a k) (window b k))
      (pot (window (child a) l) (window (child b) l)) := by
  have hflip : ¬(0 < diff (child a) (child b) (n+2) ↔ diff a b n < 0) := by
    have h0 : diff a b n ≠ 0 := (sign_top hk hf).2
    omega
  cases hc : a (k+1) with
  | false =>
    cases hu : a (k+2) with
    | true => exact (hflip (sign_advance_black hk hf hc hu)).elim
    | false =>
      have := unique_front hg (advance hf hc).1
      subst l
      exact advance_motion hf hq hr hc hu
  | true =>
    have hne := hf.2
    cases hw : east (window a k) (window b k) with
    | false =>
      have hh := hold hf hc (by
        unfold east window at hw
        cases ha : a k <;> cases hb : b k <;> simp_all)
      have := unique_front hg hh.1
      subst l
      rw [← hw]
      exact hold_motion hf hq hr hc hw
    | true =>
      by_cases hr1 : (a k = false → prev a k = true ∧ (prev b k || prev (prev b) k) = true) ∧
          (b k = false → prev b k = true ∧ (prev a k || prev (prev a) k) = true)
      · exact (hflip (sign_retreat_one hk hf hc hr1)).elim
      · apply False.elim
        apply no_long hk hl hf hg hsize hw
        apply retreat_long hf hc
        unfold east window at hw
        cases ha : a k <;> cases hb : b k <;> simp_all

/-! ## The finite contradiction

If the black neighbour has appeared by tick 80, the last 15 steps gain
30 in depth. Otherwise the first 80 steps gain at most 122. Comparing
powers at the endpoints avoids logarithms and real arithmetic.
-/

private theorem initialStretch (k p : Nat → Nat) (e : Nat → Bool)
    (hm : ∀ i, i < 95 → Motion (k i) (k (i+1)) (e i) (e (i+1)) (p i) (p (i+1))) :
    ∀ i, i ≤ 95 → e i = false → 2*k i + p 0 = 2*k 0 + 3*i + p i := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi he
    have h := hm i (by omega)
    have hf : e i = false := by
      cases hx : e i with
      | false => rfl
      | true => exact (Bool.false_ne_true (he.symm.trans (h.1 hx).1)).elim
    specialize ih (by omega) hf
    have := h.2 hf he
    omega

private theorem suffix (k p : Nat → Nat) (e : Nat → Bool)
    (hm : ∀ i, i < 95 → Motion (k i) (k (i+1)) (e i) (e (i+1)) (p i) (p (i+1)))
    (h : e 80 = true) :
    ∀ i, i ≤ 15 → e (80+i) = true ∧ k (80+i) = k 80 + 2*i := by
  intro i
  induction i with
  | zero => simp [h]
  | succ i ih =>
    intro hi
    obtain ⟨he, hk⟩ := ih (by omega)
    obtain ⟨hf, ht⟩ := (hm (80+i) (by omega)).1 he
    exact ⟨hf, by rw [← Nat.add_assoc, ht, hk]; omega⟩

/-- A front satisfying the clock law cannot stay within the indicated
multiplicative envelope around tripling for 96 successive rows. -/
private theorem impossible (k p : Nat → Nat) (e : Nat → Bool) (d : Nat)
    (hp : ∀ i, p i ≤ 4)
    (hm : ∀ i, i < 95 → Motion (k i) (k (i+1)) (e i) (e (i+1)) (p i) (p (i+1)))
    (bounds : ∀ i, i < 96 → 23 * (3^i * d) < 48 * 2^(k i) ∧ 4 * 2^(k i) < 25 * (3^i * d)) :
    False := by
  cases h : e 80 with
  | false =>
    have h1 := initialStretch k p e hm 80 (by decide) h
    have h2 := hp 80
    have hu := Nat.pow_le_pow_right (by decide : 0 < 2) (show k 80 ≤ k 0 + 122 by omega)
    rw [Nat.pow_add] at hu
    have h3 := (bounds 80 (by decide)).1
    have h4 := (bounds 0 (by decide)).2
    omega
  | true =>
    have hl : k 95 = k 80 + 30 := (suffix k p e hm h 15 (by decide)).2
    have h3 := (bounds 80 (by decide)).1
    have h4 := (bounds 95 (by decide)).2
    rw [hl, Nat.pow_add] at h4
    omega

/-- Denominator-cleared sum of the absolute changes of the 101 masks. -/
def cost (b : Nat → Int) : Nat → Nat
  | 0 => 0
  | i+1 => 3 * cost b i + (b i).natAbs

private theorem scaled_error (d b : Nat → Int)
    (hd : ∀ i, d (i+1) = 3 * d i - 2 * b i) :
    ∀ i, (d i - 3^i * d 0).natAbs ≤ 2 * cost b i := by
  intro i
  induction i with
  | zero => simp [cost]
  | succ i ih =>
    rw [cost, hd, Int.pow_succ, Int.mul_assoc, Int.mul_left_comm]
    omega

private theorem small_cost (d : Nat) (b : Nat → Int)
    (hb : 48 * cost b 96 ≤ 3^96 * d) :
    ∀ i, i ≤ 96 → 48 * cost b i ≤ 3^i * d := by
  have mono (m : Nat) : ∀ i, i ≤ m → 48 * cost b m ≤ 3^m * d → 48 * cost b i ≤ 3^i * d := by
    induction m with
    | zero =>
      intro i hi
      rw [show i = 0 by omega]
      exact id
    | succ m ih =>
      intro i hi hm
      rcases Nat.eq_or_lt_of_le hi with rfl | hlt
      · exact hm
      · apply ih i (by omega)
        rw [cost, Nat.pow_succ, Nat.mul_right_comm] at hm
        omega
  exact fun i hi => mono 96 i hi hb

/-- Small total cost traps all magnitudes close to exact tripling. -/
private theorem envelope (d b : Nat → Int)
    (hd : ∀ i, d (i+1) = 3 * d i - 2 * b i)
    (hb : 48 * cost b 96 ≤ 3^96 * (d 0).natAbs) :
    ∀ i, i ≤ 96 →
      23 * (3^i * (d 0).natAbs) ≤ 24 * (d i).natAbs ∧
      24 * (d i).natAbs ≤ 25 * (3^i * (d 0).natAbs) := by
  intro i hi
  have hc := small_cost _ b hb i hi
  have he := scaled_error d b hd i
  have heq : ((3 : Int)^i * d 0).natAbs = 3^i * (d 0).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_pow]
    rfl
  omega

private theorem window_bound
    (k p : Nat → Nat) (e : Nat → Bool) (d b : Nat → Int)
    (hd : ∀ i, d (i+1) = 3 * d i - 2 * b i)
    (hu : ∀ i, (d i).natAbs < 2^(k i + 1))
    (hl : ∀ i, 2^(k i) < 2 * max (d i).natAbs (d (i+1)).natAbs)
    (hp : ∀ i, p i ≤ 4)
    (hm : ∀ i, 2 * (d i).natAbs < (d (i+1)).natAbs →
      (0 < d (i+1) ↔ 0 < d i) → 4 * (b i).natAbs < 2^(k i) →
      4 * (b (i+1)).natAbs < 2^(k (i+1)) →
      Motion (k i) (k (i+1)) (e i) (e (i+1)) (p i) (p (i+1))) :
    3^96 * (d 0).natAbs < 48 * cost b 96 := by
  apply Nat.lt_of_not_ge
  intro hb
  have hen := envelope d b hd hb
  have bounds (i : Nat) (hi : i < 96) :
      23 * (3^i * (d 0).natAbs) < 48 * 2^(k i) ∧ 4 * 2^(k i) < 25 * (3^i * (d 0).natAbs) := by
    have h1 := hen i (by omega)
    have h2 := hen (i+1) (by omega)
    have h3 := hu i
    have h4 := hl i
    rw [Nat.pow_succ] at h3
    rw [Nat.pow_succ, Nat.mul_right_comm (3^i)] at h2
    omega
  have quiet (i : Nat) (hi : i < 96) :
      16 * (b i).natAbs ≤ 3^i * (d 0).natAbs ∧ 4 * (b i).natAbs < 2^(k i) := by
    have h1 := small_cost _ _ hb (i+1) (by omega)
    rw [cost, Nat.pow_succ, Nat.mul_right_comm (3^i)] at h1
    have h2 := bounds i hi
    omega
  apply impossible k p e (d 0).natAbs hp _ bounds
  intro i hi
  have h1 := hen i (by omega)
  have h2 := quiet i (by omega)
  have h3 := hd i
  have h4 := bounds i (by omega)
  exact hm i (by omega) (by omega) h2.2 (quiet (i+1) (by omega)).2

/-! ## Application to rows

Only the **difference** needs a finite width. The two rows may have an
arbitrary common western extension. The reading of the marks reaches
two depths farther than the reading of the damage.
-/

def run (a : Row) : Nat → Row
  | 0 => a
  | i+1 => child (run a i)

def change (a b : Row) (n i : Nat) : Int :=
  diff (mark (run a i)) (mark (run b i)) (n + 2*i + 2)

private theorem difference_tick {a b : Row} {n k : Nat} (hk : k < n) (hf : Front a b k) :
    diff (child a) (child b) (n+2) = 3 * diff a b n - 2 * diff (mark a) (mark b) (n+2) := by
  have he : diff a b (n+2) = diff a b n :=
    (drop_high (by omega : k < n+2) hf.1).trans (drop_high hk hf.1).symm
  rw [← he]
  unfold diff
  rw [partial_sum, partial_sum, prev, prev, prev, prev, prev, prev,
    hf.1 n hk, hf.1 (n+1) (by omega)]
  omega

private theorem child_injective {a b : Row} (h : child a = child b) : a = b := by
  funext j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have hp : prev a j = prev b j := by
      cases j with
      | zero => rfl
      | succ j => exact ih j (by omega)
    have hq : prev (prev a) j = prev (prev b) j := by
      rcases j with _ | _ | j
      · rfl
      · rfl
      · exact ih j (by omega)
    have he := congrFun h j
    rw [child, child, hp, hq] at he
    exact (show ∀ x y p q, Rule30Jen.rule x p q = Rule30Jen.rule y p q →
      x = y by decide) _ _ _ _ he

private theorem front_exists {a b : Row} (hne : a ≠ b) :
    ∀ n, (∀ j, n ≤ j → a j = b j) → ∃ k, k < n ∧ Front a b k := by
  intro n
  induction n with
  | zero =>
    intro h
    exact (hne (funext fun i => h i (by omega))).elim
  | succ n ih =>
    intro h
    by_cases he : a n = b n
    · have ht (j : Nat) (hj : n ≤ j) : a j = b j := by
        rcases Nat.eq_or_lt_of_le hj with rfl | hlt
        · exact he
        · exact h j hlt
      obtain ⟨k, hk, hf⟩ := ih ht
      exact ⟨k, by omega, hf⟩
    · exact ⟨n, by omega, h, he⟩

private theorem fronts {a b : Row} {n : Nat} (hne : a ≠ b) (hag : ∀ j, n ≤ j → a j = b j) :
    ∀ i, ∃ k, k < n + 2*i ∧ Front (run a i) (run b i) k := by
  intro i
  induction i with
  | zero => exact front_exists hne n hag
  | succ i ih =>
    obtain ⟨k, hk, hf⟩ := ih
    have hne' : child (run a i) ≠ child (run b i) := by
      exact fun he => hf.2 (congrFun (child_injective he) k)
    exact front_exists hne' _ (fun j hj => child_agree hf.1 j (by omega))

/-- For any pair of distinct rows agreeing from depth n westward,
the absolute signed damage is strictly less than 16 times the sum
of the next 96 absolute changes of marks discounted by powers of 3.
Both sides are multiplied by 3^96. -/
theorem discount96 {a b : Row} {n : Nat} (hne : a ≠ b) (hag : ∀ j, n ≤ j → a j = b j) :
    3^96 * (diff a b n).natAbs < 48 * cost (change a b n) 96 := by
  let k (i : Nat) := Classical.choose (fronts hne hag i)
  have hf (i : Nat) : k i < n + 2*i ∧ Front (run a i) (run b i) (k i) :=
    Classical.choose_spec (fronts hne hag i)
  let x (i : Nat) := window (run a i) (k i)
  let y (i : Nat) := window (run b i) (k i)
  let p (i : Nat) := pot (x i) (y i)
  let e (i : Nat) := east (x i) (y i)
  let d (i : Nat) := diff (run a i) (run b i) (n + 2*i)
  have ht (i : Nat) : d (i+1) = diff (child (run a i)) (child (run b i)) (n + 2*i + 2) := by
    unfold d
    rw [show n + 2*(i+1) = n + 2*i + 2 by omega]
    rfl
  have hq (i : Nat) (h : 4 * (change a b n i).natAbs < 2^(k i)) : Quiet (x i) (y i) :=
    quiet_of_small (by have := (hf i).1; omega : k i < n + 2*i + 2) h
  apply window_bound k p e d (change a b n)
  · intro i
    rw [ht]
    exact difference_tick (hf i).1 (hf i).2
  · exact fun i => one_row_bound (hf i).1 (hf i).2
  · intro i
    rw [ht]
    exact two_row_bound (hf i).1 (hf i).2
  · exact fun i => pot_le (x i) (y i)
  · intro i hsize hs h1 h2
    rw [ht] at hsize hs
    exact motion (hf i).1 (by have := (hf (i+1)).1; omega) (hf i).2 (hf (i+1)).2
      hsize hs (hq i h1) (hq (i+1) h2)

/-! ## Convergence without real arithmetic

For nonnegative sequences the properties "f(i)/3^i tends to zero" and
"the sum of f(i)/3^i is finite" are both preserved by addition, domination
and shifting forward. This lets the same finite estimates prove both
criteria. The definitions use natural-number tests for the positive
tolerances 1/m and natural upper bounds for nonnegative partial sums.
-/

def Vanishes (f : Nat → Nat) : Prop :=
  ∀ m : Nat, ∃ n, ∀ i, n ≤ i → m * f i < 3^i

def mass (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => 3 * mass f i + f i

/-- The nonnegative partial sums are 3 times mass(i) / 3^i. -/
def Summable (f : Nat → Nat) : Prop :=
  ∃ c : Nat, ∀ i, mass f i ≤ 3^i * c

private structure Stable (P : (Nat → Nat) → Prop) : Prop where
  zero : P (fun _ => 0)
  add : ∀ {f g}, P f → P g → P (fun i => f i + g i)
  lower : ∀ {f g}, P f → (∀ i, g i ≤ f i) → P g
  shift : ∀ {f}, P f → P (fun i => f (i+1))

private theorem Stable.scale {P} (h : Stable P) {f} (hf : P f) (m : Nat) :
    P (fun i => m * f i) := by
  induction m with
  | zero => simpa using h.zero
  | succ m ih => simpa [Nat.succ_mul] using h.add ih hf

private theorem vanishes_stable : Stable Vanishes := by
  constructor
  · intro m
    exact ⟨0, fun i _ => by simp [Nat.pow_pos]⟩
  · intro f g hf hg m
    obtain ⟨n, hn⟩ := hf (2*m)
    obtain ⟨k, hk⟩ := hg (2*m)
    refine ⟨max n k, fun i hi => ?_⟩
    specialize hn i (by omega)
    specialize hk i (by omega)
    rw [Nat.mul_assoc] at hn hk
    rw [Nat.mul_add]
    omega
  · intro f g hf h m
    obtain ⟨n, hn⟩ := hf m
    exact ⟨n, fun i hi => Nat.lt_of_le_of_lt (Nat.mul_le_mul_left m (h i)) (hn i hi)⟩
  · intro f hf m
    obtain ⟨n, hn⟩ := hf (3*m)
    refine ⟨n, fun i hi => ?_⟩
    specialize hn (i+1) (by omega)
    rw [Nat.mul_assoc, Nat.pow_succ] at hn
    change m * f (i+1) < 3^i
    omega

private theorem summable_stable : Stable Summable := by
  constructor
  · refine ⟨0, fun i => ?_⟩
    induction i with
    | zero => simp [mass]
    | succ i ih => simp [mass] at ih ⊢; omega
  · intro f g hf hg
    obtain ⟨n, hn⟩ := hf
    obtain ⟨k, hk⟩ := hg
    refine ⟨n+k, fun i => ?_⟩
    have he : mass (fun t => f t + g t) i = mass f i + mass g i := by
      induction i with
      | zero => rfl
      | succ i ih => rw [mass, mass, mass, ih]; omega
    rw [he, Nat.mul_add]
    exact Nat.add_le_add (hn i) (hk i)
  · intro f g hf h
    obtain ⟨n, hn⟩ := hf
    refine ⟨n, fun i => Nat.le_trans ?_ (hn i)⟩
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih => rw [mass, mass]; exact Nat.add_le_add (Nat.mul_le_mul_left 3 ih) (h i)
  · intro f hf
    obtain ⟨n, hn⟩ := hf
    refine ⟨3*n, fun i => ?_⟩
    have he : mass (fun j => f (j+1)) i ≤ mass f (i+1) := by
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        change 3 * mass (fun j => f (j+1)) i + f (i+1) ≤ 3 * mass f (i+1) + f (i+1)
        exact Nat.add_le_add (Nat.mul_le_mul_left 3 ih) (Nat.le_refl _)
    specialize hn (i+1)
    rw [Nat.pow_succ, Nat.mul_assoc] at hn
    exact Nat.le_trans he hn

private theorem Stable.windows {P} (h : Stable P) (b : Nat → Int)
    (hb : P (fun i => (b i).natAbs)) (m : Nat) :
    P (fun i => cost (fun j => b (i+j)) m) := by
  have aux (r : Nat) : P (fun i => (b (i+r)).natAbs) := by
    induction r with
    | zero => exact hb
    | succ r ih =>
      simpa only [Nat.add_right_comm _ 1 r, Nat.add_assoc] using h.shift ih
  induction m with
  | zero => exact h.zero
  | succ m ih => exact h.add (h.scale ih 3) (aux m)

def damage (a b : Row) (n i : Nat) : Int :=
  diff (run a i) (run b i) (n + 2*i)

/-- Front depths read in frames of widths n, n+2, ... -/
def Tracks (a b : Row) (n : Nat) (k : Nat → Nat) : Prop :=
  ∀ i, k i < n + 2*i ∧ Front (run a i) (run b i) (k i)

theorem tracks_exist {a b : Row} {n : Nat} (hne : a ≠ b) (hag : ∀ j, n ≤ j → a j = b j) :
    ∃ k, Tracks a b n k :=
  ⟨fun i => Classical.choose (fronts hne hag i), fun i => Classical.choose_spec (fronts hne hag i)⟩

private theorem run_add (a : Row) (i j : Nat) : run (run a i) j = run a (i+j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [run, ih]; rfl

private theorem Tracks.restart {a b n k} (h : Tracks a b n k) (i : Nat) :
    (damage a b n i).natAbs ≤ 48 * cost (fun j => change a b n (i+j)) 96 := by
  obtain ⟨hk,hf⟩ := h i
  have he : change (run a i) (run b i) (n + 2*i) = fun j => change a b n (i+j) := by
    funext j
    simp [change, run_add, Nat.mul_add, Nat.add_assoc]
  have hne : run a i ≠ run b i := fun eq => hf.2 (congrFun eq _)
  have ht := discount96 (n := n + 2*i) hne (fun j hj => hf.1 j (by omega))
  rw [he] at ht
  unfold damage
  omega

theorem Tracks.tick {a b n k} (h : Tracks a b n k) (i : Nat) :
    damage a b n (i+1) = 3 * damage a b n i - 2 * change a b n i := by
  unfold damage
  rw [show n + 2*(i+1) = n + 2*i + 2 by omega]
  exact difference_tick (h i).1 (h i).2

private theorem Tracks.estimates {a b n k} (h : Tracks a b n k) {P} (hs : Stable P) :
    (P (fun i => (change a b n i).natAbs) ↔ P (fun i => (damage a b n i).natAbs)) ∧
    (P (fun i => (damage a b n i).natAbs) ↔ P (fun i => 2^(k i))) := by
  constructor
  · constructor
    · intro hc
      exact hs.lower (hs.scale (hs.windows (change a b n) hc 96) 48) h.restart
    · intro hd
      apply hs.lower (hs.add (hs.scale hd 3) (hs.shift hd))
      intro i
      change (change a b n i).natAbs ≤ 3 * (damage a b n i).natAbs + (damage a b n (i+1)).natAbs
      have := h.tick i
      omega
  · constructor
    · intro hd
      apply hs.lower (hs.scale (hs.add hd (hs.shift hd)) 2)
      intro i
      change 2^(k i) ≤ 2 * ((damage a b n i).natAbs + (damage a b n (i+1)).natAbs)
      have ht : 2^(k i) < 2 * max (damage a b n i).natAbs (damage a b n (i+1)).natAbs := by
        unfold damage
        rw [show n + 2*(i+1) = n + 2*i + 2 by omega]
        exact two_row_bound (h i).1 (h i).2
      omega
    · intro hk
      apply hs.lower (hs.scale hk 2)
      intro i
      have ht : (damage a b n i).natAbs < 2^(k i+1) := one_row_bound (h i).1 (h i).2
      rw [Nat.pow_succ] at ht
      exact Nat.le_of_lt (by rwa [Nat.mul_comm])

/-- Absolute convergence of discounted mark changes is equivalent to
summability of the equally discounted front scale. -/
theorem absolute_iff {a b n k} (h : Tracks a b n k) :
    Summable (fun i => (change a b n i).natAbs) ↔ Summable (fun i => 2^(k i)) :=
  (h.estimates summable_stable).1.trans (h.estimates summable_stable).2

/-! ## The signed series -/

/-- For i terms, 3 times this total divided by 3^i is the signed partial sum. -/
def total (b : Nat → Int) : Nat → Int
  | 0 => 0
  | i+1 => 3 * total b i + b i

/-- Cauchy criterion for the series. The sum on the interval [i,i+r)
is exactly 3 times the signed total for that interval divided by 3^(i+r). -/
def Converges (b : Nat → Int) : Prop :=
  ∀ m : Nat, ∃ n, ∀ i, n ≤ i → ∀ r,
    3 * m * (total (fun j => b (i+j)) r).natAbs < 3^(i+r)

private theorem terms_vanish {b} (hc : Converges b) : Vanishes (fun i => (b i).natAbs) := by
  intro m
  obtain ⟨n, hn⟩ := hc m
  refine ⟨n, fun i hi => ?_⟩
  specialize hn i hi 1
  simp only [total, Int.mul_zero, Int.zero_add, Nat.add_zero, Nat.mul_assoc, Nat.pow_succ] at hn
  change m * (b i).natAbs < 3^i
  omega

private theorem balance {a b n k} (h : Tracks a b n k) (i r : Nat) :
    2 * total (fun j => change a b n (i+j)) r =
      3^r * damage a b n i - damage a b n (i+r) := by
  induction r with
  | zero => simp [total]
  | succ r ih =>
    rw [total, ← Nat.add_assoc, h.tick (i+r), Int.pow_succ, Int.mul_assoc, Int.mul_left_comm]
    omega

private theorem cauchy_of_vanishing {a b n k} (h : Tracks a b n k)
    (hd : Vanishes (fun i => (damage a b n i).natAbs)) :
    Converges (change a b n) := by
  intro m
  obtain ⟨N, hN⟩ := hd (3*m)
  refine ⟨N, fun i hi r => ?_⟩
  have hr := hN (i+r) (by omega)
  have hi' := Nat.mul_lt_mul_of_pos_left (hN i hi) (by exact Nat.pow_pos (by decide : 0 < 3) : 0 < 3^r)
  rw [Nat.mul_comm (3^r) (3^i), ← Nat.pow_add, Nat.mul_left_comm (3^r)] at hi'
  have ht := balance h i r
  have ha : 2 * (total (fun j => change a b n (i+j)) r).natAbs ≤
      3^r * (damage a b n i).natAbs + (damage a b n (i+r)).natAbs := by
    have hh : ((3 : Int)^r * damage a b n i).natAbs = 3^r * (damage a b n i).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_pow]
      rfl
    omega
  have hb := Nat.mul_le_mul_left (3*m) ha
  rw [Nat.mul_add, Nat.mul_left_comm (3*m) 2] at hb
  change 3 * m * (damage a b n (i+r)).natAbs < 3^(i+r) at hr
  change 3 * m * (3^r * (damage a b n i).natAbs) < 3^(i+r) at hi'
  omega

/-- Convergence, vanishing terms and vanishing discounted front scale
are equivalent. No asymptotic speed assumption is required. -/
theorem convergence_iff {a b n k} (h : Tracks a b n k) :
    (Converges (change a b n) ↔ Vanishes (fun i => (change a b n i).natAbs)) ∧
    (Vanishes (fun i => (change a b n i).natAbs) ↔ Vanishes (fun i => 2^(k i))) := by
  obtain ⟨h1,h2⟩ := h.estimates vanishes_stable
  exact ⟨⟨terms_vanish, fun hv => cauchy_of_vanishing h (h1.mp hv)⟩, h1.trans h2⟩

/-- If the series converges then 2/3 of its sum equals the initial damage.
The error after i terms is given with the denominator 3^i cleared. -/
theorem sum_recovers {a b n k} (h : Tracks a b n k) (hc : Converges (change a b n)) :
    Vanishes (fun i => (3^i * diff a b n - 2 * total (change a b n) i).natAbs) := by
  have hd := (h.estimates vanishes_stable).1.mp (terms_vanish hc)
  apply vanishes_stable.lower hd
  intro i
  have ht := balance h 0 i
  simp only [Nat.zero_add] at ht
  change 2 * total (change a b n) i =
    3^i * diff a b n - damage a b n i at ht
  rw [ht]
  omega

end DamagePyramid.Discount
