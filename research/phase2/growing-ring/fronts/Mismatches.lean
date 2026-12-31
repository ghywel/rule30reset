module

public import Speed
public import Bridge

/-!
# What an unlocked front carries

`Bridge` proves that a deadline for the lock in the past and a growth of mismatches in the future
are the same number. With the deadlines for one and two changed cells of
`Rule30CheckerboardPerturbationCones` this gives a theorem without hypotheses: a front that has been
unlocked for 19 ticks has at least three mismatches among its first 120 cells (`three_within_120`),
and no window does this for 18 ticks (`not_by_18`). With the speed bound of `Speed` the front need
not be followed (`growth_in_place`, `three_in_place`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30CheckerboardFronts

open Rule30Realization (evol)
open Rule30CheckerboardLock Rule30CheckerboardPerturbationCones Rule30Bridge

private theorem wt_mono (y : Row) {a b : Nat} (h : a ≤ b) : wt y a ≤ wt y b := by
  induction b with
  | zero => simp [show a = 0 by omega]
  | succ b ih =>
    by_cases e : a = b + 1
    · subst a; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

private theorem wt_step (y : Row) {a : Nat} (h : y a ≠ cb a) : wt y (a + 1) = wt y a + 1 := by
  rw [wt, ite_eq_right h]

/-- Mismatches at three places count for three. -/
private theorem three (y : Row) {a b c w : Nat} (ab : a < b) (bc : b < c) (cw : c < w)
    (ha : y a ≠ cb a) (hb : y b ≠ cb b) (hc : y c ≠ cb c) : 2 < wt y w := by
  have := wt_step y ha
  have := wt_step y hb
  have := wt_step y hc
  have := wt_mono y (show a + 1 ≤ b by omega)
  have := wt_mono y (show b + 1 ≤ c by omega)
  have := wt_mono y (show c + 1 ≤ w by omega)
  omega

/-- Every finite change with at most two cells has entered the lock 19 ticks back. -/
theorem two_by_19 : ByTime 2 19 := by
  intro y w front right few
  have start : ∃ A : Nat, A ≤ 1 ∧ y A ≠ cb A ∧ ∀ i : Int, i < A → y i = cb i := by
    by_cases h : y 0 = cb 0
    · refine ⟨1, by omega, by simpa [h] using front.2, ?_⟩
      intro i hi
      by_cases e : i = 0
      · rw [e, h]
      · exact front.1 i (by omega)
    · exact ⟨0, by omega, h, fun i hi => front.1 i hi⟩
  obtain ⟨A, -, hA, before⟩ := start
  have inside : ∀ i : Int, y i ≠ cb i → ∃ n : Nat, i = n ∧ A ≤ n ∧ n < w := by
    intro i h
    have : ¬ i < A := fun l => h (before i l)
    have : ¬ (w : Int) ≤ i := fun l => h (right i l)
    exact ⟨i.toNat, by omega, by omega, by omega⟩
  by_cases more : ∃ i : Int, i ≠ A ∧ y i ≠ cb i
  · obtain ⟨i, ne, hi⟩ := more
    obtain ⟨B, rfl, AB, Bw⟩ := inside i hi
    have lt : (A : Int) < B := by omega
    have e : y = flip2 A B := by
      funext j
      unfold flip2
      by_cases a : j = A ∨ j = B
      · rw [ite_eq_left a]
        have : y j ≠ cb j := by rcases a with rfl | rfl <;> assumption
        revert this
        cases y j <;> cases cb j <;> decide
      · rw [ite_eq_right a]
        apply Classical.byContradiction
        intro n
        obtain ⟨C, rfl, AC, Cw⟩ := inside j n
        by_cases l : C < B
        · have := three y (show A < C by omega) l Bw hA n hi
          omega
        · have := three y (show A < B by omega) (show B < C by omega) Cw hA hi n
          omega
    obtain ⟨z, L, ez, l⟩ := two_cell_perturbation_enters_lock A B lt
    exact ⟨19, Nat.le_refl _, z, L, by rw [ez, e], l⟩
  · have e : y = flip1 A := by
      funext j
      unfold flip1
      by_cases a : j = A
      · subst a
        rw [ite_eq_left rfl]
        revert hA
        cases y (A : Int) <;> cases cb (A : Int) <;> decide
      · rw [ite_eq_right a]
        exact Classical.byContradiction fun n => more ⟨j, a, n⟩
    have clean : ∀ i, (A : Int) < i → flip1 A i = cb i := by
      intro i hi
      simp [flip1, show i ≠ A by omega]
    have ez := evol_iterPred (flip1 A) A clean 11
    by_cases p : (A : Int) % 2 = 0
    · exact ⟨11, by omega, _, _, by rw [ez, e], single_cell_even_lock A p 11 (by omega) _ ez⟩
    · exact ⟨11, by omega, _, _, by rw [ez, e],
        single_cell_odd_lock A (by omega) 11 (by omega) _ ez⟩

/-- A front that has been unlocked for 19 ticks or more has at least three mismatches among its first
120 cells, whatever lies to the right. -/
theorem three_within_120 (x : Row) (un : ∀ L, ¬ Lock x L) (t : Nat) (late : 19 ≤ t)
    (front : Front (evol x t)) : 2 < wt (evol x t) 120 :=
  forces_of_byTime 2 19 two_by_19 x un t late front

/-- Nineteen is exact. For 18 ticks no window is wide enough. -/
theorem not_by_18 : ¬ ∃ W, Forces 2 18 W := by
  rw [← same_deadline]
  intro h
  have clean : ∀ i, (13 : Int) < i → flip2 1 13 i = cb i := by
    intro i hi
    simp [flip2, show ¬ (i = 1 ∨ i = 13) by omega]
  obtain ⟨t, le, z, L, e, l⟩ := h (flip2 1 13) 14
    ⟨fun i hi => by simp [flip2, show ¬ (i = 1 ∨ i = 13) by omega], by decide⟩
    (fun i hi => clean i (by omega)) (by decide)
  have back : evol (iterPred (flip2 1 13) 13 18) (18 - t) = z := by
    apply evol_unique_of_cb_right t _ _ 13
    · rw [← Rule30CheckerboardPerturbationCones.evol_add, show 18 - t + t = 18 by omega,
        evol_iterPred _ _ clean, e]
    · intro i hi
      rw [← Rule30CheckerboardPerturbationCones.evol_add, show 18 - t + t = 18 by omega,
        evol_iterPred _ _ clean]
      exact clean i hi
  exact two_cell_not_locked_at_18 _ (evol_iterPred _ _ clean 18)
    ⟨_, lock_run _ (18 - t) L (by rw [back]; exact l)⟩


/-- The front of `Bridge` is a front at 0. -/
theorem front_iff (y : Int → Bool) : Front y ↔ FrontAt y 0 := by
  unfold Front FrontAt
  have a : cb 0 = false := by decide
  have b : cb 1 = true := by decide
  rw [a, b, Int.zero_add]
  constructor
  · rintro ⟨l, h⟩
    refine ⟨rfl, l, fun ⟨u, v⟩ => ?_⟩
    rcases h with h | h
    · exact h u
    · exact h v
  · rintro ⟨-, l, h⟩
    refine ⟨l, ?_⟩
    by_cases u : y 0 = false
    · exact Or.inr fun v => h ⟨u, v⟩
    · exact Or.inl u

private theorem wt_shift (y : Int → Bool) {n : Nat} (even : n % 2 = 0) :
    ∀ m, wt (shiftCfg n y) m ≤ wt y (n + m)
  | 0 => Nat.zero_le _
  | m + 1 => by
    have := wt_shift y even m
    have e : ((shiftCfg n y) m = cb m) ↔ y ((n + m : Nat) : Int) = cb ((n + m : Nat) : Int) := by
      rw [shiftCfg, show ((n + m : Nat) : Int) = (n : Int) + m by omega, cb_even_add _ (by omega),
        Int.add_comm]
    rw [show n + (m + 1) = (n + m) + 1 by omega, wt, wt]
    simp only [e]
    omega

/-- Growth in a fixed frame. If every change of at most `k` cells has entered the lock `T` ticks
back, then a row that starts with an unlocked front at 0 shows more than `k` mismatches among its first
`2 t + 6 + k (3 T + 2)` cells at every tick `t` from `T` on. -/
theorem growth_in_place {k T : Nat} (h : ByTime k T) {x : Int → Bool} (f : FrontAt x 0)
    (un : ¬ Lock x 0) (t : Nat) (late : T ≤ t) :
    k < wt (evol x t) (2 * t + 6 + k * (3 * T + 2)) := by
  obtain ⟨n, g, -, le⟩ := front_run x f un t
  have := credit_le x 0
  rw [Int.zero_add] at g
  have even : (n : Int) % 2 = 0 := g.1
  have front : Front (evol (shiftCfg n x) t) := by
    rw [front_iff]
    refine ⟨rfl, fun i hi => ?_, ?_⟩
    · rw [evol_shift, g.2.1 _ (by omega), Int.add_comm, cb_even_add _ even]
    · rw [evol_shift, evol_shift, Int.zero_add, Int.zero_add, Int.add_comm]
      exact g.2.2
  have none : ∀ L, ¬ Lock (shiftCfg n x) L := by
    intro L l
    have l' := lock_shift (d := -(n : Int)) (by omega) l
    have e : shiftCfg (-(n : Int)) (shiftCfg n x) = x := by
      funext i; simp [shiftCfg, Int.add_assoc, show -(n : Int) + n = 0 by omega]
    rw [e] at l'
    have := front_unique (z := x) f (p := 0) (q := L - -(n : Int)) ?_
    · exact un (this ▸ l')
    · refine ⟨l'.choose_spec.1, (lock_front l').1, fun ⟨u, _⟩ => ?_⟩
      have v := (lock_front l').2
      rw [u] at v
      have := l'.choose_spec.1
      simp [cb] at v
      omega
  have a := forces_of_byTime k T h _ none t late front
  have b : wt (evol (shiftCfg n x) t) (2 + k * (3 * T + 2)) ≤
      wt (evol x t) (n + (2 + k * (3 * T + 2))) := by
    have e : evol (shiftCfg n x) t = shiftCfg n (evol x t) := by
      funext i; exact evol_shift _ _ _ _
    rw [e]
    exact wt_shift _ (by omega) _
  have c := wt_mono (evol x t)
    (show n + (2 + k * (3 * T + 2)) ≤ 2 * t + 6 + k * (3 * T + 2) by omega)
  omega

/-- A row that starts with an unlocked front at 0 shows at least three mismatches among its first
`2 t + 124` cells at every tick `t` from 19 on. -/
theorem three_in_place {x : Int → Bool} (f : FrontAt x 0) (un : ¬ Lock x 0) (t : Nat)
    (late : 19 ≤ t) : 2 < wt (evol x t) (2 * t + 124) :=
  growth_in_place two_by_19 f un t late

end Ruliology.CellularAutomata.Rule30CheckerboardFronts
