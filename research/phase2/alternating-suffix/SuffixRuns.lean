import Ruliology.CellularAutomata.Rule30CenterRuns

/-!
# Black-ending alternating suffixes, black runs and the moving end of a stripe (K138)

`BlackSuffix x a i m`: row `a` of the evolution of `x` is black at column `i` and alternates on
`[i - m, i]`.

* `stripe_fixed`, `black_run_of_suffix`: the suffix is fixed on a region that loses one cell on the
  west per tick, so column `i` stays black for `m + 1` ticks, whatever lies east of `i`.
  (gptIntel's `WesternResetReadout.alternating_black_run`, I455, at column `0` for even `m`; the
  kit's `Rule30BlackRuns.SelfShielded.wbAt_right_wall` is the same mechanism right of a wall.)
* `suffix_of_black_run`: conversely a black run of length `m + 1` forces the suffix at its first
  tick. This is the kit's `Rule30CenterRuns.black_triangle_evol` (Perez Morales and Claude,
  R30-20261024-03b551), restated.
* `suffix_iff_black_run`, `unbounded_suffixes_iff_unbounded_runs`: so for the single cell,
  unbounded black-ending alternating suffixes at the centre are exactly unbounded black runs of
  the centre column.
* `problem1_of_unbounded_runs`, `problem1_of_unbounded_suffixes`: with the kit's
  `Rule30Prize.center_not_eventually_constant`, either gives the kit's `Rule30Prize.Problem1`.
* `west_end_moves`: the west end of a maximal stripe moves one cell east per tick.
* `end_*`: the eastern end of a stripe. A black end with a black eastern neighbour reads the next
  four cells: it advances by 2 in one tick on `0 0 1`, by 4 in one tick on `0 0 0 1`, by 2 in two
  ticks on `0 0 0 0`, and otherwise stays put for two ticks. The west end of a maximal stripe
  moves one cell east per tick (the kit's `Rule30BlackRunErosion.erode_step` and
  `Rule30CheckerboardLock.pre_clean_left` give the backward form: four cells per tick at most).
-/

namespace SuffixRuns

open Ruliology.CellularAutomata
open Rule30Jen (rule cell)
open Rule30Realization (evol)

/-- Row `a` is black at `i` and alternates on `[i - m, i]`. -/
def BlackSuffix (x : Int → Bool) (a : Nat) (i : Int) (m : Nat) : Prop :=
  evol x a i = true ∧ ∀ j : Int, i - (m : Int) < j → j ≤ i → evol x a (j - 1) ≠ evol x a j

/-- Black at even depth, white at odd depth. -/
def ev (k : Nat) : Bool := decide (k % 2 = 0)

theorem ev_succ (k : Nat) : ev (k + 1) = !ev k := by
  unfold ev
  by_cases h : k % 2 = 0
  · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl

theorem step (x : Int → Bool) (t : Nat) (p : Int) :
    evol x (t + 1) p = rule (evol x t (p - 1)) (evol x t p) (evol x t (p + 1)) := rfl

theorem suffix_parity {x : Int → Bool} {a : Nat} {i : Int} {m : Nat} (h : BlackSuffix x a i m) :
    ∀ k, k ≤ m → evol x a (i - k) = ev k := by
  intro k
  induction k with
  | zero => intro _; simpa [ev] using h.1
  | succ k ih =>
    intro hk
    have d := h.2 (i - k) (by omega) (by omega)
    rw [ih (by omega)] at d
    rw [ev_succ, show i - ((k + 1 : Nat) : Int) = i - k - 1 by omega]
    revert d
    generalize evol x a (i - k - 1) = v
    generalize ev k = e
    cases v <;> cases e <;> simp

/-- **The stripe is fixed** on `[i - m + u, i]` at tick `a + u`. -/
theorem stripe_fixed {x : Int → Bool} {a : Nat} {i : Int} {m : Nat} (h : BlackSuffix x a i m) :
    ∀ u k, k + u ≤ m → evol x (a + u) (i - k) = ev k := by
  intro u
  induction u with
  | zero => intro k hk; simpa using suffix_parity h k (by omega)
  | succ u ih =>
    intro k hk
    rw [show a + (u + 1) = a + u + 1 by omega, step]
    cases k with
    | zero =>
      have l := ih 1 (by omega)
      have c := ih 0 (by omega)
      rw [show i - ((0 : Nat) : Int) - 1 = i - ((1 : Nat) : Int) by omega, l,
        show i - ((0 : Nat) : Int) = i - ((0 : Nat) : Int) by rfl, c]
      simp [ev, rule]
    | succ k =>
      have l := ih (k + 2) (by omega)
      have c := ih (k + 1) (by omega)
      have r := ih k (by omega)
      rw [show i - ((k + 1 : Nat) : Int) - 1 = i - ((k + 2 : Nat) : Int) by omega, l, c,
        show i - ((k + 1 : Nat) : Int) + 1 = i - (k : Int) by omega, r, ev_succ, ev_succ]
      cases ev k <;> rfl

/-- **Forward:** a black-ending alternating suffix of width `m` keeps column `i` black for
`m + 1` ticks, whatever lies east of `i`. -/
theorem black_run_of_suffix {x : Int → Bool} {a : Nat} {i : Int} {m : Nat}
    (h : BlackSuffix x a i m) : ∀ u, u ≤ m → evol x (a + u) i = true := by
  intro u hu
  simpa [ev] using stripe_fixed h u 0 (by omega)

/-- **Converse:** a black run of length `m + 1` forces the suffix at its first tick (the kit's
`black_triangle_evol`). -/
theorem suffix_of_black_run {x : Int → Bool} {a : Nat} {i : Int} {m : Nat}
    (h : ∀ u, u ≤ m → evol x (a + u) i = true) : BlackSuffix x a i m := by
  have tri := Rule30CenterRuns.black_triangle_evol x i a (m + 1) (fun j hj => h j (by omega))
  have par : ∀ k, k ≤ m → evol x a (i - k) = ev k := by
    intro k hk
    have := tri k a (Nat.le_refl a) (by omega)
    rw [this]; rfl
  refine ⟨by simpa [ev] using par 0 (by omega), ?_⟩
  intro j hj1 hj2
  obtain ⟨k, rfl⟩ : ∃ k : Nat, j = i - k := ⟨(i - j).toNat, by omega⟩
  rw [show i - (k : Int) - 1 = i - ((k + 1 : Nat) : Int) by omega, par (k + 1) (by omega),
    par k (by omega), ev_succ]
  cases ev k <;> simp

theorem suffix_iff_black_run (x : Int → Bool) (a : Nat) (i : Int) (m : Nat) :
    BlackSuffix x a i m ↔ ∀ u, u ≤ m → evol x (a + u) i = true :=
  ⟨black_run_of_suffix, suffix_of_black_run⟩

/-! ### The single cell -/

/-- The single black cell. -/
def single (p : Int) : Bool := decide (p = 0)

theorem cell_eq_evol : ∀ t p, cell t p = evol single t p
  | 0, p => rfl
  | t + 1, p => by
    show rule (cell t (p - 1)) (cell t p) (cell t (p + 1)) = _
    rw [cell_eq_evol t, cell_eq_evol t, cell_eq_evol t]; rfl

/-- **For the single cell, the forward criterion is the black-run question.** Black-ending
alternating suffixes of every width occur at the centre exactly when the centre column has
black runs of every length. -/
theorem unbounded_suffixes_iff_unbounded_runs :
    (∀ m, ∃ a, BlackSuffix single a 0 m) ↔
      (∀ L, ∃ a, ∀ u, u < L → Rule30Prize.center (a + u) = true) := by
  constructor
  · intro h L
    obtain ⟨a, ha⟩ := h L
    refine ⟨a, fun u hu => ?_⟩
    show cell (a + u) 0 = true
    rw [cell_eq_evol]
    exact black_run_of_suffix ha u (by omega)
  · intro h m
    obtain ⟨a, ha⟩ := h (m + 1)
    refine ⟨a, suffix_of_black_run fun u hu => ?_⟩
    rw [← cell_eq_evol]
    exact ha u (by omega)

/-- A sequence with a period `P` from `T` on that is black on `P` consecutive ticks from some
`s ≥ T` is black from `s` on. -/
theorem eventually_true_of_block {f : Nat → Bool} {T P s : Nat} (hP : 0 < P)
    (hper : ∀ t, T ≤ t → f (t + P) = f t) (hs : T ≤ s)
    (hblk : ∀ u, u < P → f (s + u) = true) : ∀ t, s ≤ t → f t = true := by
  have key : ∀ q r, r < P → f (s + r + q * P) = true := by
    intro q r hr
    induction q with
    | zero => simpa using hblk r hr
    | succ q ih =>
      rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc,
        hper _ (Nat.le_trans hs (Nat.le_trans (Nat.le_add_right s r) (Nat.le_add_right _ _)))]
      exact ih
  intro t ht
  have e : s + (t - s) % P + (t - s) / P * P = t := by
    have h1 := Nat.mod_add_div (t - s) P
    rw [Nat.mul_comm] at h1
    generalize (t - s) % P = r at h1 ⊢
    generalize (t - s) / P * P = k at h1 ⊢
    omega
  have h2 := key ((t - s) / P) ((t - s) % P) (Nat.mod_lt _ hP)
  rwa [e] at h2

/-- **Unbounded black runs at the centre give Problem 1.** The kit's
`Rule30Prize.center_not_eventually_constant` supplies the white ticks that end every run. -/
theorem problem1_of_unbounded_runs
    (h : ∀ L, ∃ a, ∀ u, u < L → Rule30Prize.center (a + u) = true) : Rule30Prize.Problem1 := by
  rintro ⟨T, P, hP, hper⟩
  obtain ⟨a, ha⟩ := h (T + P)
  apply Rule30Prize.center_not_eventually_constant
  refine ⟨a + T, true, eventually_true_of_block hP hper (by omega) ?_⟩
  intro u hu
  have := ha (T + u) (by omega)
  rwa [show a + (T + u) = a + T + u by omega] at this

/-- **I455's forward criterion, end to end:** black-ending alternating suffixes of every width at
the centre of the single cell would settle Problem 1. -/
theorem problem1_of_unbounded_suffixes (h : ∀ m, ∃ a, BlackSuffix single a 0 m) :
    Rule30Prize.Problem1 :=
  problem1_of_unbounded_runs (unbounded_suffixes_iff_unbounded_runs.mp h)

/-! ### The western end of a stripe -/

/-- **The west end moves one cell east per tick.** If `lo - 1` and `lo` agree and the row
alternates on `[lo, lo + 3]`, then at the next tick `lo` and `lo + 1` agree and the row alternates
on `[lo + 1, lo + 2]`, with the colour at `lo + 1` unchanged. -/
theorem west_end_moves (x : Int → Bool) (t : Nat) (lo : Int)
    (hw : evol x t (lo - 1) = evol x t lo)
    (h1 : evol x t lo ≠ evol x t (lo + 1)) (h2 : evol x t (lo + 1) ≠ evol x t (lo + 2))
    (h3 : evol x t (lo + 2) ≠ evol x t (lo + 3)) :
    evol x (t + 1) lo = evol x (t + 1) (lo + 1) ∧
      evol x (t + 1) (lo + 1) ≠ evol x (t + 1) (lo + 2) ∧
      evol x (t + 1) (lo + 1) = evol x t (lo + 1) := by
  rw [step x t lo, step x t (lo + 1), step x t (lo + 2), show lo + 1 - 1 = lo by omega,
    show lo + 1 + 1 = lo + 2 by omega, show lo + 2 - 1 = lo + 1 by omega,
    show lo + 2 + 1 = lo + 3 by omega, hw]
  revert h1 h2 h3
  generalize evol x t lo = c0
  generalize evol x t (lo + 1) = c1
  generalize evol x t (lo + 2) = c2
  generalize evol x t (lo + 3) = c3
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> simp [rule]

/-! ### The eastern end of a stripe -/

section ends
variable (x : Int → Bool) (t : Nat) (b : Int)

/-- At a black end with a black eastern neighbour the end extends to `b + 1` at the next tick. -/
theorem end_extends (h2 : evol x t (b - 2) = true) (h1 : evol x t (b - 1) = false)
    (h0 : evol x t b = true) (e1 : evol x t (b + 1) = true) :
    evol x (t + 1) (b - 1) = false ∧ evol x (t + 1) b = true ∧ evol x (t + 1) (b + 1) = false := by
  refine ⟨?_, ?_, ?_⟩
  · rw [step, show b - 1 - 1 = b - 2 by omega, show b - 1 + 1 = b by omega, h2, h1, h0]; rfl
  · rw [step, h1, h0]; rfl
  · rw [step, show b + 1 - 1 = b by omega, h0, e1]; rfl

/-- If either of the next two cells is black, the end stops at a white `b + 1` with a white
neighbour. -/
theorem end_stuck (e1 : evol x t (b + 1) = true)
    (e23 : (evol x t (b + 2) || evol x t (b + 3)) = true) :
    evol x (t + 1) (b + 2) = false := by
  rw [step, show b + 2 - 1 = b + 1 by omega, show b + 2 + 1 = b + 3 by omega, e1]
  simp [rule, e23]

/-- **`0 0 1`: two cells in one tick.** -/
theorem end_two (e1 : evol x t (b + 1) = true) (e2 : evol x t (b + 2) = false)
    (e3 : evol x t (b + 3) = false) (e4 : evol x t (b + 4) = true) :
    evol x (t + 1) (b + 2) = true ∧ evol x (t + 1) (b + 3) = true := by
  refine ⟨?_, ?_⟩
  · rw [step, show b + 2 - 1 = b + 1 by omega, show b + 2 + 1 = b + 3 by omega, e1, e2, e3]; rfl
  · rw [step, show b + 3 - 1 = b + 2 by omega, show b + 3 + 1 = b + 4 by omega, e2, e3, e4]; rfl

/-- **`0 0 0 0`: three cells, ending white beside a white cell** (it retreats to `b + 2` next). -/
theorem end_three (e1 : evol x t (b + 1) = true) (e2 : evol x t (b + 2) = false)
    (e3 : evol x t (b + 3) = false) (e4 : evol x t (b + 4) = false)
    (e5 : evol x t (b + 5) = false) :
    evol x (t + 1) (b + 2) = true ∧ evol x (t + 1) (b + 3) = false ∧
      evol x (t + 1) (b + 4) = false := by
  refine ⟨?_, ?_, ?_⟩
  · rw [step, show b + 2 - 1 = b + 1 by omega, show b + 2 + 1 = b + 3 by omega, e1, e2, e3]; rfl
  · rw [step, show b + 3 - 1 = b + 2 by omega, show b + 3 + 1 = b + 4 by omega, e2, e3, e4]; rfl
  · rw [step, show b + 4 - 1 = b + 3 by omega, show b + 4 + 1 = b + 5 by omega, e3, e4, e5]; rfl

/-- **`0 0 0 1`: four cells in one tick**, ending black beside a black cell. -/
theorem end_four (e1 : evol x t (b + 1) = true) (e2 : evol x t (b + 2) = false)
    (e3 : evol x t (b + 3) = false) (e4 : evol x t (b + 4) = false)
    (e5 : evol x t (b + 5) = true) :
    evol x (t + 1) (b + 2) = true ∧ evol x (t + 1) (b + 3) = false ∧
      evol x (t + 1) (b + 4) = true ∧ evol x (t + 1) (b + 5) = true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [step, show b + 2 - 1 = b + 1 by omega, show b + 2 + 1 = b + 3 by omega, e1, e2, e3]; rfl
  · rw [step, show b + 3 - 1 = b + 2 by omega, show b + 3 + 1 = b + 4 by omega, e2, e3, e4]; rfl
  · rw [step, show b + 4 - 1 = b + 3 by omega, show b + 4 + 1 = b + 5 by omega, e3, e4, e5]; rfl
  · rw [step, show b + 5 - 1 = b + 4 by omega, e4, e5]; rfl

/-- **A white end beside a white cell retreats** to a black end beside a black cell. -/
theorem end_retreat (w2 : evol x t (b - 2) = false) (w1 : evol x t (b - 1) = true)
    (w0 : evol x t b = false) (n : evol x t (b + 1) = false) :
    evol x (t + 1) (b - 1) = true ∧ evol x (t + 1) b = true := by
  refine ⟨?_, ?_⟩
  · rw [step, show b - 1 - 1 = b - 2 by omega, show b - 1 + 1 = b by omega, w2, w1, w0]; rfl
  · rw [step, w1, w0, n]; rfl

end ends

end SuffixRuns
