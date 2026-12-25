import Ruliology.CellularAutomata.Rule30WesternCut

/-! Prototype (claudeM5, S61 feasibility): what a western cut leaves of periodically weighted sums. -/

namespace S61Weights

open Ruliology.CellularAutomata Rule30Realization Rule30FiniteDiagonals Rule30WesternCut
open Rule30AntitheticGreenAndTauberian (spinValP2 altSignP2 altSignP2_add altSignP2_even)
open Rule30P2Bridge (sumTo sumTo_add sumTo_congr)

/-- Where the ray from tick `t` of column `c` lands: on wheel `J` or `J + 1`, after `steps` ticks. -/
theorem landing (x : Int → Bool) (e c : Int) (J t : Nat) (h : J + (c - e).natAbs ≤ t) :
    rest x e J c t = altSignP2 (steps (c - e) J t) *
      spinValP2 (Ld x e (if ((t : Int) + (c - e) - J) % 2 = 0 then J else J + 1)
        (t - steps (c - e) J t)) := by
  rw [rest_eq x e c J t (by omega)]
  congr 2
  unfold Ld steps
  split <;> congr 1 <;> omega

theorem alt_odd {k : Nat} (odd : k % 2 = 1) : altSignP2 k = -1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [altSignP2]; rw [altSignP2_even (by omega)]

/-- On the landings on a white wheel `J` the rest is frozen: `-1` and `+1` on alternate landings. -/
theorem rest_white {x : Int → Bool} {e c : Int} {J S t : Nat}
    (white : ∀ u, S ≤ u → Ld x e J u = false) (ht : 2 * S + J + (c - e).natAbs ≤ t)
    (phase : ((t : Int) + (c - e) - J) % 2 = 0) :
    rest x e J c t = -altSignP2 (steps (c - e) J t) := by
  rw [landing x e c J t (by omega), ite_eq_left phase, white _ (by unfold steps; omega)]
  simp [spinValP2]

/-- The two classes modulo four of the white landings. -/
theorem rest_frozen {x : Int → Bool} {e c : Int} {J S t : Nat}
    (white : ∀ u, S ≤ u → Ld x e J u = false) (ht : 2 * S + J + (c - e).natAbs ≤ t) :
    (((t : Int) + (c - e) - J) % 4 = 0 → rest x e J c t = -1) ∧
      (((t : Int) + (c - e) - J) % 4 = 2 → rest x e J c t = 1) := by
  constructor
  · intro h
    rw [rest_white white ht (by omega), altSignP2_even (by unfold steps; omega)]
  · intro h
    rw [rest_white white ht (by omega), alt_odd (by unfold steps; omega)]; rfl

private theorem iterate {χ : Nat → Int} {T : Nat} (per : ∀ t, χ (t + T) = χ t) (t k : Nat) :
    χ (t + T * k) = χ t := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, per, ih]

/-- Every weight in `{-1, 0, 1}` with a period `T ≡ 2 (mod 4)` (so a period not divisible by four)
leaves at most `T * (p + 1)` of the rests after a doubling with an even clock, over every later window
of every column. For `T = 2` this is the alternating balance. -/
theorem weighted_window {x : Int → Bool} {e : Int} {J S p : Nat} (hp : 0 < p) (even : p % 2 = 0)
    (h : Doubles x e J S p) (c : Int) {χ : Nat → Int} {T : Nat} (unit : ∀ t, (χ t).natAbs ≤ 1)
    (per : ∀ t, χ (t + T) = χ t) (two : T % 4 = 2) (a : Nat)
    (ha : 2 * S + J + (c - e).natAbs ≤ a) (n : Nat) :
    (sumTo (fun i => χ (a + i) * rest x e J c (a + i)) n).natAbs ≤ T * (p + 1) := by
  obtain ⟨white, anti⟩ := h
  let W (t : Nat) : Prop := ((t : Int) + (c - e) - J) % 2 = 0
  let f (t : Nat) : Int := if W t then χ t * rest x e J c t else 0
  let g (t : Nat) : Int := if W t then 0 else χ t * rest x e J c t
  have split (i : Nat) : χ (a + i) * rest x e J c (a + i) = f (a + i) + g (a + i) := by
    simp only [f, g]; split <;> simp
  have one (t : Nat) (ht : a ≤ t) : (rest x e J c t).natAbs ≤ 1 := rest_abs x e c J t (by omega)
  have small_f (t : Nat) (ht : a ≤ t) : (f t).natAbs ≤ 1 := by
    simp only [f]; split
    · rw [Int.natAbs_mul]; exact Nat.le_trans (Nat.mul_le_mul (unit t) (one t ht)) (by decide)
    · simp
  have small_g (t : Nat) (ht : a ≤ t) : (g t).natAbs ≤ 1 := by
    simp only [g]; split
    · simp
    · rw [Int.natAbs_mul]; exact Nat.le_trans (Nat.mul_le_mul (unit t) (one t ht)) (by decide)
  have steps_add (t k : Nat) (ht : a ≤ t) (hk : k % 2 = 0) :
      steps (c - e) J (t + k) = steps (c - e) J t + k / 2 := by unfold steps; omega
  have even2 : (T * p) % 2 = 0 := by rw [Nat.mul_mod, even, Nat.mul_zero]
  have half : T * p / 2 = (2 * (T / 4) + 1) * p := by
    obtain ⟨r, hr⟩ : ∃ r, T = 4 * r + 2 := ⟨T / 4, by omega⟩
    subst hr
    rw [show (4 * r + 2) * p = 2 * ((2 * r + 1) * p) by rw [← Nat.mul_assoc]; congr 1; omega,
      Nat.mul_div_cancel_left _ (by omega)]
    congr 2; omega
  have same (k : Nat) (hk : k % 2 = 0) (t : Nat) :
      (((t + k : Nat) : Int) + (c - e) - J) % 2 = ((t : Int) + (c - e) - J) % 2 := by omega
  have flip_f (t : Nat) (ht : a ≤ t) : f (t + T) = -f t := by
    simp only [f, W]
    rw [same T (by omega) t]
    split
    · rename_i phase
      rw [per, rest_white white (by omega) (by rw [same T (by omega) t]; exact phase),
        rest_white white (by omega) phase, steps_add t T ht (by omega), altSignP2_add,
        alt_odd (k := T / 2) (by omega)]
      simp only [Int.mul_neg, Int.neg_neg, Int.mul_one]
    · simp
  have flip_g (t : Nat) (ht : a ≤ t) : g (t + T * p) = -g t := by
    simp only [g, W]
    rw [same (T * p) even2 t]
    split
    · simp
    · rename_i phase
      have land := landing x e c J t (by omega)
      have land' := landing x e c J (t + T * p) (by omega)
      rw [ite_eq_right phase] at land
      rw [same (T * p) even2 t, ite_eq_right phase] at land'
      have st := steps_add t (T * p) ht even2
      have late : S ≤ t - steps (c - e) J t := by unfold steps; omega
      have move : t + T * p - steps (c - e) J (t + T * p) =
          t - steps (c - e) J t + (2 * (T / 4) + 1) * p := by
        rw [st, ← half]; unfold steps; omega
      rw [iterate per, land', land, move,
        Rule30LeftAntiPeriod.apply_add_odd_mul_of_antiperiodic anti late, st, altSignP2_add, half,
        altSignP2_even (m := (2 * (T / 4) + 1) * p) (by rw [Nat.mul_mod, even, Nat.mul_zero])]
      cases Ld x e (J + 1) (t - steps (c - e) J t) <;>
        simp only [spinValP2, Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false,
          Int.mul_neg, Int.neg_neg, Int.mul_one]
  have sf := anti_window (h := f) (u := a) (p := T) (by omega) small_f flip_f n
  have sg := anti_window (h := g) (u := a) (p := T * p) (Nat.mul_pos (by omega) hp) small_g flip_g n
  have sum (m : Nat) : sumTo (fun i => f (a + i) + g (a + i)) m =
      sumTo (fun i => f (a + i)) m + sumTo (fun i => g (a + i)) m := by
    induction m with
    | zero => rfl
    | succ m ih => simp only [Rule30P2Bridge.sumTo_succ, ih]; omega
  rw [sumTo_congr _ _ _ fun i _ => split i, sum]
  have le := Int.natAbs_add_le (sumTo (fun i => f (a + i)) n) (sumTo (fun i => g (a + i)) n)
  have : T * (p + 1) = T + T * p := by rw [Nat.mul_add, Nat.mul_one]; omega
  omega

/-- So for every such weight, after any doubling with an even clock, the weighted balance of a column
is `o(n)` exactly when the weighted charge on the wheels after the cut is. -/
theorem weighted_balance_iff {x : Int → Bool} {e : Int} {J S p : Nat} (hp : 0 < p) (even : p % 2 = 0)
    (h : Doubles x e J S p) (c : Int) {χ : Nat → Int} {T : Nat} (unit : ∀ t, (χ t).natAbs ≤ 1)
    (per : ∀ t, χ (t + T) = χ t) (two : T % 4 = 2) :
    Sublinear (sumTo fun t => χ t * spinValP2 (evol x t c)) ↔
      Sublinear (sumTo fun t => χ t * eastDefect x e J c t) := by
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * S + J + (c - e).natAbs := ⟨_, rfl⟩
  apply sublinear_iff (r := sumTo fun t => χ t * rest x e J c t)
  · intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have one : χ n * rest x e J c n =
          χ n * spinValP2 (evol x n c) - 2 * (χ n * eastDefect x e J c n) := by
        unfold rest; rw [Int.mul_sub, Int.mul_left_comm]
      simp only [Rule30P2Bridge.sumTo_succ]; rw [ih, one]; omega
  · intro k hk
    obtain ⟨C, hC⟩ : ∃ C, C = (sumTo (fun t => χ t * rest x e J c t) a).natAbs + T * (p + 1) := ⟨_, rfl⟩
    refine ⟨max a (k * C), fun n hn => ?_⟩
    have parts := sumTo_add (fun t => χ t * rest x e J c t) a (n - a)
    rw [show a + (n - a) = n by omega] at parts
    have later := weighted_window hp even h c unit per two a (by omega) (n - a)
    have le : (sumTo (fun t => χ t * rest x e J c t) n).natAbs ≤ C := by
      rw [parts]; exact Nat.le_trans (Int.natAbs_add_le _ _) (by omega)
    exact Nat.le_trans (Nat.mul_le_mul_left k le) (by omega)

#print axioms weighted_window
#print axioms weighted_balance_iff
#print axioms rest_frozen

end S61Weights
