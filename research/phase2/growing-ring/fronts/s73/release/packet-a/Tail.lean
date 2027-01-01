import Ruliology.CellularAutomata.Rule30CheckerboardLockEntry

/-! A finite test for a front, and the speed limit in a periodic tail.
Run with Lean 4.35.0 after S73 kit patch 1. -/

namespace Ruliology.CellularAutomata.Rule30CheckerboardFronts
open Rule30Realization (evol)
open Rule30CheckerboardLock
open Rule30CheckerboardPerturbationCones
open Rule30ZeroBoundaryBarriers (evol_local)

/-- The first equal adjacent pair ends at the first mismatch with the checkerboard. -/
private theorem pair_at {y : Int → Bool} {q : Int} (f : FrontAt y q) :
    ∃ i, q ≤ i ∧ i ≤ q + 1 ∧ y (i - 1) = y i ∧ ∀ j, j < i → y (j - 1) ≠ y j := by
  have h := f.1
  have prior : ∀ j, j < q → y (j - 1) ≠ y j := by
    intro j hj
    rw [f.2.1 _ (by omega), f.2.1 j hj, cb_sub_one]
    cases cb j <;> decide
  have c : y (q - 1) = true := by
    rw [f.2.1 _ (by omega)]
    simp [cb, show (q - 1) % 2 = 1 by omega]
  cases a : y q with
  | true => exact ⟨q, by omega, by omega, c.trans a.symm, prior⟩
  | false =>
    have b : y (q + 1) = false := Bool.eq_false_iff.mpr (fun e => f.2.2 ⟨a, e⟩)
    refine ⟨q + 1, by omega, by omega, by simp [a, b], fun j hj => ?_⟩
    by_cases lt : j < q
    · exact prior j lt
    rw [show j = q by omega, c, a]
    decide

/-- The 2t+2 initial cells feeding the first equal pair have no identical copy anywhere
strictly to their left, even at an odd shift and even with overlap. -/
theorem first_pair_word {x : Int → Bool} {t : Nat} {q : Int} (f : FrontAt (evol x t) q) :
    ∃ i, q ≤ i ∧ i ≤ q + 1 ∧ evol x t (i-1) = evol x t i ∧
      ∀ d : Int, 0 < d → ∃ j, i - 1 - t ≤ j ∧ j ≤ i + t ∧ x (j-d) ≠ x j := by
  obtain ⟨i, l, r, pair, prior⟩ := pair_at f
  refine ⟨i, l, r, pair, fun d hd => Classical.byContradiction fun no => ?_⟩
  have eq : ∀ j, i - 1 - t ≤ j → j ≤ i + t → shiftCfg (-d) x j = x j := by
    intro j lo hi
    rw [shiftCfg, show j + -d = j-d by omega]
    exact Classical.byContradiction fun ne => no ⟨j, lo, hi, ne⟩
  have u := evol_local eq t (i - 1) (by omega) (by omega)
  have v := evol_local eq t i (by omega) (by omega)
  rw [evol_shift] at u v
  apply prior (i-d) (by omega)
  rw [show i-d-1 = i-1 + -d by omega, show i-d = i + -d by omega, u, v, pair]

/-- If a periodic tail of any positive period d begins at a, every front at time t lies
at or before a+t+d. This includes fronts which were initially locked. -/
theorem periodic_tail {x : Int → Bool} {a d q : Int} {t : Nat}
    (pos : 0 < d) (tail : ∀ j, a ≤ j → x (j+d) = x j)
    (f : FrontAt (evol x t) q) : q ≤ a + t + d := by
  obtain ⟨i, lo, _, _, diff⟩ := first_pair_word f
  obtain ⟨j, l, _, ne⟩ := diff d pos
  apply Classical.byContradiction
  intro gt
  exact ne (by simpa using (tail (j-d) (by omega)).symm)

/-- A lock at time t constrains how early the periodic tail can start. -/
theorem periodic_lock {x : Int → Bool} {a d p q : Int} {t : Nat}
    (pos : 0 < d) (tail : ∀ j, a ≤ j → x (j+d) = x j)
    (f : FrontAt x p) (locked : Lock (evol x t) q) : p + 3 * t ≤ a + d := by
  have := periodic_tail pos tail (front_of_lock locked)
  have := front_unique f (front_of_lock (lock_run x t q locked))
  omega

private def whiteTail (i : Int) : Bool := if i < 0 then cb i else false

private theorem white_two : evol whiteTail 2 = shiftCfg (-2) whiteTail := by
  funext i
  by_cases left : i < -2
  · have e : evol whiteTail 2 i = evol cb 2 i := by
      apply evol_local (a := i-2) (b := i+2)
      · intro j _ hj
        simp [whiteTail, show j < 0 by omega]
      all_goals omega
    have e2 : evol cb 2 i = cb i := by simp only [evol, cb_fixed]
    rw [e, e2, shiftCfg, whiteTail, ite_eq_left (by omega)]
    rw [Int.add_comm, cb_even_add _ (by decide)]
  by_cases r : 2 ≤ i
  · simp only [evol, shiftCfg, whiteTail, Rule30Jen.rule]
    simp (disch := omega) only [ite_eq_right]
    rfl
  have : i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 := by omega
  rcases this with h | h | h | h <;> subst i <;> decide

/-- The rate one is sharp. White from zero on gives front 2n at every time 2n. -/
theorem white_speed : ∃ x : Int → Bool, (∀ i, 0 ≤ i → x i = false) ∧
    ∀ n : Nat, FrontAt (evol x (2*n)) (2*n) := by
  refine ⟨whiteTail, fun i hi => by simp [whiteTail, show ¬ i < 0 by omega], fun n => ?_⟩
  have formula (k : Nat) (i : Int) : evol whiteTail (2*k) i = whiteTail (i-2*k) := by
    induction k generalizing i with
    | zero => simp [evol]
    | succ k ih =>
      rw [show 2*k.succ = 2 + 2*k by omega, evol_add, white_two, evol_shift, ih]
      congr 1
      omega
  refine ⟨by omega, fun i hi => ?_, ?_⟩
  · rw [formula, whiteTail, ite_eq_left (by omega), show i - 2*n = -(2*(n:Int)) + i by omega,
        cb_even_add _ (by omega)]
  · rw [formula, formula, show 2*(n:Int)+1-2*n = 1 by omega]
    simp [whiteTail]

end Ruliology.CellularAutomata.Rule30CheckerboardFronts
