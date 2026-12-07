import Ruliology.CellularAutomata.Rule30Realization

/-! Endpoint accounting for a forecaster that calls every black parent's
successor correctly. A white parent gets a black prediction with probability
one third. Costs are three times the expected number of errors. -/
namespace BlackForecast

open Ruliology.CellularAutomata.Rule30Realization (evol realize conf)
open Ruliology.CellularAutomata.Rule30Jen (rule)

theorem black_exact (row : Int → Bool) (t : Nat) (i : Int)
    (hb : evol row t i = true) :
    evol row (t+1) i = !(evol row t (i-1)) := by simp [evol,rule,hb]

def count (x : Nat → Bool) (a b : Bool) : Nat → Nat
  | 0 => 0
  | n+1 => count x a b n + if x n = a ∧ x (n+1) = b then 1 else 0

def cost (x : Nat → Bool) (n : Nat) := count x false false n + 2*count x false true n

theorem accounting (x : Nat → Bool) (n : Nat) :
    cost x n + count x true true n + (x 0).toNat = n + (x n).toNat := by
  unfold cost
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count, count, count]
    cases h : x n <;> cases h' : x (n+1) <;> simp [h,h'] at * <;> omega

theorem expected_error_bound (x : Nat → Bool) (n : Nat) : cost x n ≤ n+1 := by
  have h := accounting x n
  cases hn : x n <;> simp [hn] at h <;> omega

/-- In hindsight, the better of the two constant predictions on white
parents has at most this many errors. -/
theorem best_fixed_bound (x : Nat → Bool) (n : Nat) :
    3 * min (count x false false n) (count x false true n) ≤ n+1 := by
  have h := expected_error_bound x n
  unfold cost at h
  omega

def cycle (i : Nat) : Bool := decide (i%3 = 2)

private theorem three_counts (a b : Bool) (k : Nat) :
    count cycle a b (3*(k+1)) = count cycle a b (3*k) + count cycle a b 3 := by
  rw [show 3*(k+1) = 3*k+3 by omega, count, count, count]
  cases a <;> cases b <;> simp [count,cycle] <;> omega

/-- For 001 repeated, both fixed white-parent forecasts err once per three
updates. The same is true in expectation for every fixed mixing probability. -/
theorem cycle_sharp (k : Nat) :
    count cycle false false (3*k) = k ∧ count cycle false true (3*k) = k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [three_counts,three_counts,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem cycle_realizable : ∃ row : Int → Bool, ∀ t, evol row t 0 = cycle t :=
  ⟨conf (fun _ => false) cycle, (realize (fun _ => false) cycle).2⟩

/-- The sharp cycle can follow a black synchronizing run of any prescribed
length, on an actual full-line Rule 30 orbit. -/
theorem sharp_after_reset (d : Nat) : ∃ row : Int → Bool,
    (∀ t < d, evol row t 0 = true) ∧ (∀ t, evol row (d+t) 0 = cycle t) := by
  let x : Nat → Bool := fun t => if t < d then true else cycle (t-d)
  have eq := (realize (fun _ => false) x).2
  exact ⟨_, fun t ht => by simpa [x,ht] using eq t,
    fun t => by simpa [x, show ¬ d+t<d by omega] using eq (d+t)⟩

/-- A finite candidate set which keeps the true strip, never grows, and
halves on every mistaken black-parent majority prediction makes at most
one such error per binary digit of its initial size. -/
theorem halving_budget (size errors : Nat → Nat) (bits : Nat)
    (init : size 0 ≤ 2^bits) (start : errors 0 = 0) (live : ∀ t, 0 < size t)
    (step : ∀ t, (errors (t+1) = errors t ∧ size (t+1) ≤ size t) ∨
                 (errors (t+1) = errors t+1 ∧ 2*size (t+1) ≤ size t)) :
    ∀ t, errors t ≤ bits := by
  have invariant (t : Nat) : 2^(errors t) * size t ≤ 2^bits := by
    induction t with
    | zero => simpa [start] using init
    | succ t ih =>
      rcases step t with ⟨same, shrink⟩ | ⟨up,half⟩
      · rw [same]
        exact Nat.le_trans (Nat.mul_le_mul_left _ shrink) ih
      · rw [up, Nat.pow_succ, Nat.mul_assoc]
        exact Nat.le_trans (Nat.mul_le_mul_left _ half) ih
  intro t
  have e := Nat.le_trans (Nat.le_mul_of_pos_right (2^(errors t)) (live t)) (invariant t)
  apply Classical.byContradiction
  intro notLe
  have := Nat.pow_lt_pow_right (by decide : 1 < 2) (show bits < errors t by omega)
  omega

end BlackForecast
