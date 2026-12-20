module
public import Last

/-!
# An entrance word never comes back

Suppose the centre is periodic with period `p` from tick `T ≥ 1` and was
not periodic, with any period, from `T - 1`. Then the centre word of length
`p` starting at `T - 1` occurs at no date from `T` on (`lastWord`). Every
window of length `p` in the periodic part has the same number of black
letters, and the window at `T - 1` has one more or one fewer. Length `p - 1`
does not suffice in general (`short`).

Conversely, under a clock of period `p` from `T ≥ 1`, if that word has no
later occurrence then `T` is the first settled tick (`entry_iff`). So the
first settled tick is one past the last occurrence of a word of length `p`
that differs from every window of the periodic part, for every period of
the tail.

Consequences.

* `back`, `pure_of_recur`: if every centre word of length `p` occurs again
  at some later date, every clock of period `p` holds from birth.
* `excluded`: then one tick with `C (t+p) ≠ C t` excludes period `p`.
* `pure_white`: a clock from birth leaves the cells at `-2` and `-1` white
  at every multiple of its period, where the centre reads `1, 1, 0`.
* `problem1_of_recurrence`: Problem 1 follows if every centre word occurs
  again later and every period has a multiple with a black cell at `-2` or
  `-1`.

The converse direction reuses `Rule30Last.pullback`. Both hypotheses of
the last statement are open on the single seed.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Disappear
open Rule30Jen Rule30Last

/-! ## Words of an arbitrary binary sequence -/

section words
variable (f : Nat → Bool)

/-- Black letters among the `n` letters of `f` from `a`. -/
def ones (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ones a n + (if f (a + n) then 1 else 0)

theorem ones_congr {s a : Nat} : ∀ {n : Nat}, (∀ i, i < n → f (s+i) = f (a+i)) →
    ones f s n = ones f a n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [ones]
    rw [ones_congr (fun i hi => h i (by omega)), h n (by omega)]

private theorem shift (a : Nat) : ∀ n : Nat,
    ones f (a+1) n + (if f a then 1 else 0) = ones f a n + (if f (a+n) then 1 else 0)
  | 0 => by simp [ones]
  | n + 1 => by
    have ih := shift a n
    simp only [ones]
    rw [show a + 1 + n = a + (n + 1) by omega]
    generalize ones f (a+1) n = x at ih ⊢
    generalize ones f a n = y at ih ⊢
    generalize (if f a then 1 else 0) = u at ih ⊢
    generalize (if f (a+n) then 1 else 0) = v at ih ⊢
    omega

/-- In a periodic part every window of length `p` has the same count. -/
theorem ones_tail {T p : Nat} (h : ∀ t, T ≤ t → f (t+p) = f t) :
    ∀ s, T ≤ s → ones f s p = ones f T p := by
  intro s hs
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
  induction d with
  | zero => rfl
  | succ d ih =>
    have e := shift f (T+d) p
    rw [h (T+d) (by omega)] at e
    rw [← Nat.add_assoc, ← ih (by omega)]
    omega

/-- **The word before the periodic part never returns.** If `f` has
period `p` from `T + 1` and not at `T`, the word of length `p` at `T`
occurs at no later date. -/
theorem sharpWord {T p : Nat} (h : ∀ t, T + 1 ≤ t → f (t+p) = f t)
    (miss : f (T+p) ≠ f T) : ∀ s, T < s → ¬ ∀ i, i < p → f (s+i) = f (T+i) := by
  intro s hs occ
  have e1 := ones_congr f occ
  have e2 := ones_tail f h s hs
  have e3 := shift f T p
  rw [e2] at e1
  rw [e1] at e3
  apply miss
  revert e3
  cases f T <;> cases f (T+p) <;> simp

/-- Length `p - 1` is not enough: here `p = 2`, the miss is at `0`, and the
single letter at `0` occurs again at `1`. -/
theorem short : ∃ (g : Nat → Bool), (∀ t, 1 ≤ t → g (t+2) = g t) ∧ g (0+2) ≠ g 0 ∧
    ∃ s, 0 < s ∧ ∀ i, i < 2 - 1 → g (s+i) = g (0+i) := by
  refine ⟨fun t => decide (t ≠ 0 ∧ t % 2 = 0), ?_, by decide, 1, by decide, ?_⟩
  · intro t ht
    simp only [decide_eq_decide]
    omega
  · intro i hi
    obtain rfl : i = 0 := by omega
    decide

end words

/-! ## The centre column -/

/-- Every centre word of length `m` occurs again at a later date. -/
def RecurLen (m : Nat) : Prop := ∀ a, ∃ s, a < s ∧ ∀ i, i < m → C (s+i) = C (a+i)

private theorem missAt {T p : Nat} (hp : 0 < p) (entry : Entry T) (pos : 0 < T)
    (h : Clock T p) : C (T-1+p) ≠ C (T-1) := by
  intro eq
  apply entry.2 (T-1) (by omega) p hp
  intro t ht
  by_cases e : t = T - 1
  · rw [e]; exact eq
  exact h t (by omega)

/-- **The entrance word never returns.** At a first settled tick `T ≥ 1`
the centre word of length `p` at `T - 1` occurs at no date from `T` on. -/
theorem lastWord {T p : Nat} (hp : 0 < p) (entry : Entry T) (pos : 0 < T)
    (h : Clock T p) : ∀ s, T ≤ s → ¬ ∀ i, i < p → C (s+i) = C (T-1+i) := by
  have miss := missAt hp entry pos h
  have h' : ∀ t, T - 1 + 1 ≤ t → C (t+p) = C t := fun t ht => h t (by omega)
  intro s hs
  exact sharpWord C h' miss s (by omega)

/-- **First entry is the last occurrence.** Under a clock of period `p`
from `T ≥ 1`, `T` is the first settled tick exactly when the word of length
`p` at `T - 1` has no occurrence from `T` on. -/
theorem entry_iff {T p : Nat} (hp : 0 < p) (h : Clock T p) (pos : 0 < T) :
    Entry T ↔ ∀ s, T ≤ s → ¬ ∀ i, i < p → C (s+i) = C (T-1+i) := by
  constructor
  · exact fun e => lastWord hp e pos h
  intro none
  refine ⟨⟨p, hp, h⟩, ?_⟩
  intro s' hs' q hq cl
  have cp : Clock s' p := pullback hq (quiet cl) h
  apply none (T - 1 + p) (by omega)
  intro i _
  rw [show T - 1 + p + i = (T - 1 + i) + p by omega]
  exact cp _ (by omega)

/-- If every word of length `p` recurs, a clock of period `p` from `T + 1`
already holds from `T`. -/
theorem back {T p : Nat} (rec : RecurLen p) (h : Clock (T+1) p) : Clock T p := by
  have eq : C (T+p) = C T := by
    apply Classical.byContradiction
    intro miss
    obtain ⟨s, lt, occ⟩ := rec T
    exact sharpWord C h miss s lt occ
  intro t ht
  by_cases e : t = T
  · rw [e]; exact eq
  exact h t (by omega)

/-- **Recurrence leaves only clocks from birth.** -/
theorem pure_of_recur {p : Nat} (rec : RecurLen p) : ∀ {T}, Clock T p → Clock 0 p
  | 0, h => h
  | _ + 1, h => pure_of_recur rec (back rec h)

/-- **One witness for one period.** If every centre word of length `p`
recurs, one tick where the centre differs from its value `p` ticks later
excludes period `p` from every start. -/
theorem excluded {p t : Nat} (rec : RecurLen p) (w : C (t+p) ≠ C t) : ∀ T, ¬ Clock T p :=
  fun _ h => w (pure_of_recur rec h t (Nat.zero_le t))

/-- **A clock from birth.** At every multiple of the period the centre
reads `1, 1, 0` and both western neighbours are white. -/
theorem pure_white {p : Nat} (h : Clock 0 p) (k : Nat) :
    C (k*p) = true ∧ C (k*p+1) = true ∧ C (k*p+2) = false ∧
      W (k*p) = false ∧ cell (k*p) (-2) = false := by
  have per (j : Nat) : C (j + k*p) = C j := periodic_mul (f := C) h k j (Nat.zero_le _)
  have c0 : C (k*p) = true := by
    have := per 0
    rw [Nat.zero_add] at this
    rw [this]; rfl
  have c1 : C (k*p+1) = true := by
    rw [Nat.add_comm, per 1]; rfl
  have c2 : C (k*p+2) = false := by
    rw [Nat.add_comm, per 2]; rfl
  have u1 : C (k*p+1) = rule (W (k*p)) (C (k*p)) (E (k*p)) := rfl
  have u2 : C (k*p+2) = rule (W (k*p+1)) (C (k*p+1)) (E (k*p+1)) := rfl
  have u3 : W (k*p+1) = rule (cell (k*p) (-2)) (W (k*p)) (C (k*p)) := rfl
  rw [c1, c0] at u1
  rw [c2, c1] at u2
  rw [c0] at u3
  have w0 : W (k*p) = false := by
    revert u1; cases W (k*p) <;> cases E (k*p) <;> simp [rule]
  have w1 : W (k*p+1) = true := by
    revert u2; cases W (k*p+1) <;> cases E (k*p+1) <;> simp [rule]
  refine ⟨c0, c1, c2, w0, ?_⟩
  rw [w1, w0] at u3
  revert u3; cases cell (k*p) (-2) <;> simp [rule]

/-- **A sufficient pair of hypotheses.** Recurrence of every centre word,
and for each period one multiple with a black western neighbour at `-1` or
`-2`, give Problem 1. -/
theorem problem1_of_recurrence (rec : ∀ p, 0 < p → RecurLen p)
    (birth : ∀ p, 0 < p → ∃ k, W (k*p) = true ∨ cell (k*p) (-2) = true) :
    Rule30Prize.Problem1 := by
  rintro ⟨T, p, hp, h⟩
  have pure := pure_of_recur (rec p hp) (T := T) h
  obtain ⟨k, hk⟩ := birth p hp
  obtain ⟨-, -, -, w, l⟩ := pure_white pure k
  rcases hk with b | b
  · rw [w] at b; exact Bool.noConfusion b
  · rw [l] at b; exact Bool.noConfusion b

end Ruliology.CellularAutomata.Rule30Disappear
