module
public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization

/-!
# The column at site 1 can continue as any binary sequence

`Rule30Realization.realize` prescribes column 0 for any right half. Here column 1 is
prescribed instead. The half beyond site 1 is the half driven by site 1 (`split`), so
the centre `steer R e` makes site 1 read any `e` with `e 0 = R 1` (`steer_east`,
`east_free`).

For each n and each continuation of site 1 after time n + 1, `seed_east` constructs
a configuration agreeing with the single seed at all sites ≥ −n and on its centre
through time n. The configuration can depend on the continuation. Two examples follow.

* `dense_markers`: the sixteen-letter word `marker` starts at site 1 every 19 ticks, so
  every 34 consecutive ticks contain a complete copy, while the centre is not eventually
  of period two;
* `no_markers`: no copy starts after time `n + 1`.

Thus even agreement at every site ≥ −n together with exclusion of centre period two
does not force recurring empty 121-tick windows or lower limiting frequency below 1/98
when the initial cells farther west are unrestricted.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EastFree
open Rule30Jen Rule30Realization

/-- The right half seen from site 2. -/
def drop (R : Int → Bool) (p : Int) : Bool := R (p + 1)

/-- The right half beyond site 1 is the half driven by site 1. -/
theorem split (R : Int → Bool) (c : Nat → Bool) :
    ∀ (t : Nat) (p : Int), 1 ≤ p → rh R c t (p + 1) = rh (drop R) (fun s => rh R c s 1) t p
  | 0, _, _ => rfl
  | t + 1, p, hp => by
    show rule (if p + 1 = 1 then c t else rh R c t (p + 1 - 1)) (rh R c t (p + 1))
        (rh R c t (p + 1 + 1)) =
      rule (if p = 1 then rh R c t 1 else rh (drop R) (fun s => rh R c s 1) t (p - 1))
        (rh (drop R) (fun s => rh R c s 1) t p) (rh (drop R) (fun s => rh R c s 1) t (p + 1))
    have h1 : ¬ (p + 1 = 1) := by omega
    rw [ite_eq_right h1, show p + 1 - 1 = p by omega, split R c t (p + 1) (by omega),
      split R c t p hp]
    by_cases h : p = 1
    · subst h
      rw [ite_eq_left rfl]
    · rw [ite_eq_right h]
      have e := split R c t (p - 1) (by omega)
      rw [show p - 1 + 1 = p by omega] at e
      rw [e]

/-- The centre that makes site 1 read `e`. -/
def steer (R : Int → Bool) (e : Nat → Bool) (t : Nat) : Bool :=
  xor (e (t + 1)) (e t || rh (drop R) e t 1)

theorem steer_east (R : Int → Bool) (e : Nat → Bool) (h0 : e 0 = R 1) :
    ∀ t, rh R (steer R e) t 1 = e t := by
  suffices h : ∀ t s, s ≤ t → rh R (steer R e) s 1 = e s from fun t => h t t (Nat.le_refl t)
  intro t
  induction t with
  | zero =>
    intro s hs
    rw [Nat.le_zero.mp hs]
    exact h0.symm
  | succ t ih =>
    intro s hs
    rcases Nat.lt_or_ge s (t + 1) with lt | ge
    · exact ih s (by omega)
    · obtain rfl : s = t + 1 := by omega
      have beyond : rh R (steer R e) t (1 + 1) = rh (drop R) e t 1 := by
        rw [split R (steer R e) t 1 (by omega)]
        exact rh_congr (drop R) t (fun r hr => ih r (by omega)) 1
      show rule (if (1 : Int) = 1 then steer R e t else rh R (steer R e) t (1 - 1))
          (rh R (steer R e) t 1) (rh R (steer R e) t (1 + 1)) = e (t + 1)
      rw [ite_eq_left rfl, ih t (Nat.le_refl t), beyond]
      exact xor_xor_cancel _ _

/-- **Site 1 is free.** Every right half and every column at site 1 that starts from it
are realized together by one configuration. -/
theorem east_free (R : Int → Bool) (e : Nat → Bool) (h0 : e 0 = R 1) :
    ∃ x : Int → Bool, (∀ p, 1 ≤ p → x p = R p) ∧ ∀ t, evol x t 1 = e t :=
  ⟨conf R (steer R e), (realize R (steer R e)).1, fun t => by
    rw [evol_conf R (steer R e) t 1, ite_eq_left (by omega)]
    exact steer_east R e h0 t⟩

private theorem seed_conf : seed = conf seed (fun t => cell t 0) :=
  unique (fun p hp => ((realize seed _).1 p hp).symm)
    (fun t => by rw [(realize seed _).2 t, evol_seed])

private theorem seed_rh (t : Nat) (p : Int) (hp : 1 ≤ p) :
    rh seed (fun s => cell s 0) t p = cell t p := by
  have h := evol_conf seed (fun s => cell s 0) t p
  rw [ite_eq_left hp, ← seed_conf, evol_seed] at h
  exact h.symm

/-- **The seed, continued at site 1.** For every `n` and every continuation `e` of the
seed's column 1 after time `n + 1`, one configuration agrees with the seed at all sites
`≥ -n`, has the seed's centre up to time `n`, and reads `e` at site 1. -/
theorem seed_east (n : Nat) (e : Nat → Bool) (agree : ∀ t, t ≤ n + 1 → e t = cell t 1) :
    ∃ x : Int → Bool, (∀ p : Int, -(n : Int) ≤ p → x p = seed p) ∧
      (∀ t, t ≤ n → evol x t 0 = cell t 0) ∧ ∀ t, evol x t 1 = e t := by
  have h0 : e 0 = seed 1 := by rw [agree 0 (by omega)]; rfl
  have same : ∀ s, s ≤ n → steer seed e s = cell s 0 := by
    intro s hs
    have y : rh (drop seed) e s 1 = cell s (1 + 1) := by
      have c1 : rh (drop seed) e s 1 =
          rh (drop seed) (fun r => rh seed (fun s => cell s 0) r 1) s 1 :=
        rh_congr (drop seed) s (fun r hr => by
          show e r = rh seed (fun s => cell s 0) r 1
          rw [agree r (by omega), seed_rh r 1 (by omega)]) 1
      rw [c1, ← split seed (fun s => cell s 0) s 1 (by omega), seed_rh s (1 + 1) (by omega)]
    have r : cell (s + 1) 1 = rule (cell s 0) (cell s 1) (cell s (1 + 1)) := rfl
    unfold steer
    rw [agree (s + 1) (by omega), agree s (by omega), y, r]
    exact (rule_left (cell s 0) (cell s 1) (cell s (1 + 1))).symm
  refine ⟨conf seed (steer seed e), fun p hp => ?_, fun t ht => ?_, fun t => ?_⟩
  · by_cases h1 : 1 ≤ p
    · exact (realize seed _).1 p h1
    · have e1 : conf seed (steer seed e) p = lc seed (steer seed e) (-p).toNat 0 := ite_eq_right h1
      have e2 : seed p = lc seed (fun t => cell t 0) (-p).toNat 0 := by
        rw [congrFun seed_conf p]
        exact ite_eq_right h1
      rw [e1, e2]
      exact lc_congr seed (-p).toNat 0 (fun s hs => same s (by omega))
  · rw [(realize seed _).2 t]
    exact same t ht
  · rw [evol_conf seed (steer seed e) t 1, ite_eq_left (by omega)]
    exact steer_east seed e h0 t

/-- A black cell at site 1 makes the next one the complement of the centre. -/
theorem flip (x : Int → Bool) (t : Nat) (h : evol x t 1 = true) :
    evol x (t + 1) 1 = !evol x t 0 := by
  have r : evol x (t + 1) 1 = rule (evol x t 0) (evol x t 1) (evol x t (1 + 1)) := rfl
  rw [r, h]
  cases evol x t 0 <;> rfl

private theorem centre_of {x : Int → Bool} {t : Nat} (h : evol x t 1 = true) :
    evol x t 0 = !evol x (t + 1) 1 := by
  rw [flip x t h]
  cases evol x t 0 <;> rfl

/-- The sixteen-letter word at site 1 (`true` is black). -/
def marker : List Bool :=
  [true, false, false, true, true, false, true, false, false, false, true, false, false, true,
    true, false]

/-- A complete copy of `marker` at site 1 occupying ticks `s` through `s + 15`. -/
def Reads (x : Int → Bool) (s : Nat) : Prop :=
  ∀ i, i < 16 → evol x (s + i) 1 = marker.getD i false

/-- The word followed by three black cells. -/
def loop : List Bool := marker ++ [true, true, true]

/-- The seed's column 1 up to time `n + 1`, then `loop` repeated. -/
def dense (n t : Nat) : Bool :=
  if t ≤ n + 1 then cell t 1 else loop.getD ((t - (n + 2)) % 19) false

private theorem dense_at (n k i : Nat) (hi : i < 19) :
    dense n (n + 2 + 19 * k + i) = loop.getD i false := by
  have h : ¬ (n + 2 + 19 * k + i ≤ n + 1) := by omega
  simp only [dense, h, ite_false]
  rw [show (n + 2 + 19 * k + i - (n + 2)) % 19 = i by omega]

/-- **Dense words without period two.** For every `n`, a configuration agreeing with the
seed at all sites `≥ -n` and on its centre up to time `n` has a complete copy of `marker`
at site 1 inside every 34 consecutive ticks from `n + 2`, and its centre is not eventually
of period two. -/
theorem dense_markers (n : Nat) :
    ∃ x : Int → Bool, (∀ p : Int, -(n : Int) ≤ p → x p = seed p) ∧
      (∀ t, t ≤ n → evol x t 0 = cell t 0) ∧
      (∀ a, n + 2 ≤ a → ∃ s, a ≤ s ∧ s + 16 ≤ a + 34 ∧ Reads x s) ∧
      ¬ ∃ T, ∀ t, T ≤ t → evol x (t + 2) 0 = evol x t 0 := by
  obtain ⟨x, left, centre, east⟩ := seed_east n (dense n) (fun t ht => by simp [dense, ht])
  have at_ (k i : Nat) (hi : i < 19) : evol x (n + 2 + 19 * k + i) 1 = loop.getD i false := by
    rw [east, dense_at n k i hi]
  refine ⟨x, left, centre, fun a ha => ?_, ?_⟩
  · refine ⟨n + 2 + 19 * ((a - (n + 2) + 18) / 19), by omega, by omega, fun i hi => ?_⟩
    rw [at_ _ i (by omega)]
    have tab : ∀ j, j < 16 → loop.getD j false = marker.getD j false := by decide
    exact tab i hi
  · rintro ⟨T, period⟩
    have black (k : Nat) : evol x (n + 2 + 19 * k) 0 = true := by
      have h1 := at_ k 0 (by decide)
      have h2 := at_ k 1 (by decide)
      rw [Nat.add_zero] at h1
      rw [centre_of (by rw [h1]; rfl), show n + 2 + 19 * k + 1 = n + 2 + 19 * k + 1 from rfl, h2]
      rfl
    have white (k j : Nat) (hj : j = 16 ∨ j = 17) : evol x (n + 2 + 19 * k + j) 0 = false := by
      have h1 := at_ k j (by omega)
      have h2 := at_ k (j + 1) (by omega)
      rw [centre_of (by rw [h1]; rcases hj with rfl | rfl <;> rfl),
        show n + 2 + 19 * k + j + 1 = n + 2 + 19 * k + (j + 1) by omega, h2]
      rcases hj with rfl | rfl <;> rfl
    have later : evol x (n + 2 + 19 * T + 19) 0 = evol x (n + 2 + 19 * T + 17) 0 := by
      have := period (n + 2 + 19 * T + 17) (by omega)
      rwa [show n + 2 + 19 * T + 17 + 2 = n + 2 + 19 * T + 19 by omega] at this
    have b := black (T + 1)
    rw [show n + 2 + 19 * (T + 1) = n + 2 + 19 * T + 19 by omega, later,
      white T 17 (Or.inr rfl)] at b
    exact Bool.false_ne_true b

/-- The seed's column 1 up to time `n + 1`, then white. -/
def quiet (n t : Nat) : Bool := if t ≤ n + 1 then cell t 1 else false

/-- **No words at all.** For every `n`, a configuration agreeing with the seed at all sites
`≥ -n` and on its centre up to time `n` has no copy of `marker` starting after `n + 1`. -/
theorem no_markers (n : Nat) :
    ∃ x : Int → Bool, (∀ p : Int, -(n : Int) ≤ p → x p = seed p) ∧
      (∀ t, t ≤ n → evol x t 0 = cell t 0) ∧ ∀ s, n + 2 ≤ s → ¬ Reads x s := by
  obtain ⟨x, left, centre, east⟩ := seed_east n (quiet n) (fun t ht => by simp [quiet, ht])
  refine ⟨x, left, centre, fun s hs r => ?_⟩
  have h := r 0 (by decide)
  rw [Nat.add_zero, east] at h
  simp [quiet, show ¬ s ≤ n + 1 by omega, marker] at h

end Ruliology.CellularAutomata.Rule30EastFree
