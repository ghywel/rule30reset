module

public import Ruliology.CellularAutomata.Rule30PeriodTwoSwapBlocks
public import Ruliology.CellularAutomata.Rule30ZeroWallDiagonals
public import Ruliology.CellularAutomata.Rule30WhiteRunLogMargin

/-!
# A quantitative black witness for any finite west beside a white wall

Number lanes inwards from the moving edge, starting at lane 0. A white interval
on lanes j+2 through j+2+n forces a monochromatic interval on lanes j through
j+n one tick earlier. Following it back hits black within j/2+1 ticks because
the first two lanes are black. For a sufficiently old band the kit's periodic
driver bound rules out a black interval of the required width.

This combines the zero-wall lanes of Rule30ZeroWallDiagonals with the clock
onset of Rule30AgedLeftDiagonals and the freely driven black-strip theorem of
Rule30WhiteRunLogMargin. The shift from a finite band to unrestricted clocks
below is only used after that whole band has entered the physical row.
-/
@[expose] public section

namespace WheelBlackBand
open Ruliology.CellularAutomata
open Rule30AgedLeftDiagonals (Recurrence PeriodFrom uniform_period period_mul)
open Rule30WhiteRunLogMargin (no_black_strip)
open Rule30ZeroWallDiagonals (E E_zero E_one E_entry)
open Rule30ZeroBoundary.IntegerForm (F iter rowOfNat zrow_rowOfNat)
open Rule30PeriodTwoSwapBlocks (Top topIter)
open Rule30GE2Returns (trace modEq_iff_traceEq iterAdd)

private theorem prior_equal {b : Nat → Nat → Bool} (recb : Recurrence b)
    {j t n : Nat} (white : ∀ i ≤ n, b (j + 2 + i) (t+1) = false) :
    ∀ i ≤ n, b (j+i) t = b j t := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have h0 := white i (by omega)
    have h1 := white (i+1) hi
    rw [show j+2+i = j+i+2 by omega, recb.2.2] at h0
    rw [show j+2+(i+1) = j+i+1+2 by omega, recb.2.2,
        show j+i+1+1 = j+i+2 by omega] at h1
    rw [← ih (by omega), ← Nat.add_assoc]
    cases ha : b (j+i) t <;> cases hb : b (j+i+1) t <;> cases hc : b (j+i+2) t <;>
      simp [ha,hb,hc] at h0 h1 ⊢

private theorem clock {b : Nat → Nat → Bool} (recb : Recurrence b) {i d : Nat}
    (h : i ≤ d) : PeriodFrom (b i) (2^d) (2^d) := by
  intro t ht
  have hle : 2^i ≤ 2^d := Nat.pow_le_pow_right (by decide) h
  have he : 2^d = 2^(d-i)*2^i := by rw [← Nat.pow_add, Nat.sub_add_cancel h]
  rw [he]
  exact period_mul (uniform_period recb i) _ t (by omega)

private theorem band {b : Nat → Nat → Bool} (recb : Recurrence b)
    (black0 : ∀ t, b 0 t = true) (black1 : ∀ t, b 1 t = true)
    {d P : Nat} (hP : P = 2^d) (j : Nat) (hj : j ≤ d) (A : Nat)
    (age : P + (2*P)*P + j ≤ A) :
    ¬ (∀ i ≤ 2*P, b (j+i) A = false) := by
  have pos : 0 < P := by rw [hP]; exact Nat.two_pow_pos _
  induction j using Nat.strongRecOn generalizing A with
  | ind j ih =>
    intro white
    match j with
    | 0 => exact Bool.noConfusion ((black0 A).symm.trans (white 0 (by omega)))
    | 1 => exact Bool.noConfusion ((black1 A).symm.trans (white 0 (by omega)))
    | k+2 =>
      obtain ⟨t, rfl⟩ : ∃ t, A = t+1 := ⟨A-1, by omega⟩
      have eq := prior_equal recb white
      cases h : b k t with
      | false =>
        exact ih k (by omega) (by omega) t (by omega) (fun i hi => (eq i hi).trans h)
      | true =>
        have per : ∀ r ≤ d, PeriodFrom (b r) P P := by
          intro r hr
          rw [hP]
          exact clock recb hr
        exact no_black_strip (b := fun i => b (k+i))
          (fun i t => by simp only [← Nat.add_assoc]; exact recb.2.2 (k+i) t)
          pos (show P + (2*P)*P ≤ t by omega) (per k (by omega))
          (per (k+1) (by omega)) (fun i hi => (eq i hi).trans h)

/-- Extend an entered band to a full array obeying the kit's recurrence. -/
private def grow (a : Nat → Bool) : Nat → Nat → Bool
  | 0 => a
  | t+1 => fun
    | 0 => grow a t 0
    | 1 => grow a t 0 || grow a t 1
    | i+2 => xor (grow a t i) (grow a t (i+1) || grow a t (i+2))

private theorem entered {L : Nat → Bool} {m H : Nat} (hm : 1 ≤ m)
    (edge : L m = true) (fin : ∀ k, m < k → L k = false) (hH : 1 ≤ H)
    (t : Nat) (j : Nat) (hj : j ≤ H) :
    grow (fun i => E L m i H) t j = E L m j (H+t) := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    rw [← Nat.add_assoc]
    match j with
    | 0 => rw [grow, ih 0 (by omega), E_zero hm edge fin, E_zero hm edge fin]
    | 1 => rw [grow, ih 0 (by omega), E_zero hm edge fin, E_one hm edge fin]; rfl
    | i+2 =>
      simp only [grow]
      rw [ih i (by omega), ih (i+1) (by omega), ih (i+2) (by omega),
        E_entry _ _ _ _ (by omega)]

/-- A black site in the specified band, in zero-wall coordinates. -/
theorem detector {L : Nat → Bool} {m d P A : Nat} (hm : 1 ≤ m)
    (edge : L m = true) (fin : ∀ k, m < k → L k = false)
    (hP : P = 2^d) (age : (2*P)*P + 5*P ≤ A) :
    ∃ i ≤ 2*P, E L m (d+i) A = true := by
  have pos : 0 < P := by rw [hP]; exact Nat.two_pow_pos _
  have small : d ≤ P := by rw [hP]; exact Nat.le_of_lt (Nat.lt_two_pow_self)
  let H := 3*P
  have hH : 1 ≤ H := by unfold H; omega
  let b := fun i t => grow (fun r => E L m r H) t i
  have recb : Recurrence b := ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  have black0 : ∀ t, b 0 t = true := by
    intro t
    unfold b
    rw [entered hm edge fin hH t 0 (by omega), E_zero hm edge fin]
  have black1 : ∀ t, b 1 t = true := by
    intro t
    unfold b
    rw [entered hm edge fin hH t 1 hH, show H+t = (H+t-1)+1 by omega, E_one hm edge fin]
  apply Classical.byContradiction
  intro no
  apply band recb black0 black1 hP d (Nat.le_refl _) (A-H) (by unfold H; omega)
  intro i hi
  unfold b
  rw [entered hm edge fin hH _ _ (by unfold H; omega),
      show H + (A-H) = A by unfold H; omega]
  cases hi' : E L m (d+i) A
  · rfl
  · exact False.elim (no ⟨i, hi, hi'⟩)

/-- The same black witness for the integer map F. The highest bit at time A is w+A. -/
theorem black_bit {X w d P A : Nat} (top : Top X w)
    (hP : P = 2^d) (age : (2*P)*P + 5*P ≤ A) :
    ∃ i ≤ 2*P, (iter F A X).testBit (w+A-(d+i)) = true := by
  have edge : rowOfNat X (w+1) = true := top.1
  have fin : ∀ k, w+1 < k → rowOfNat X k = false := by
    intro k hk
    cases k with
    | zero => omega
    | succ k => exact top.2 k (by omega)
  obtain ⟨i, hi, black⟩ := detector (by omega : 1 ≤ w+1) edge fin hP age
  have small : d ≤ P := by rw [hP]; exact Nat.le_of_lt Nat.lt_two_pow_self
  unfold E at black
  rw [zrow_rowOfNat, show w+1+A-(d+i) = w+A-(d+i)+1 by omega, rowOfNat] at black
  exact ⟨i, hi, black⟩

/-- The length n of any two matching trace windows, starting at a and b, loses
d ticks against the edge bound as soon as the lag is at least 2*4^d + 5*2^d. -/
theorem match_bound {X w a b n d P : Nat} (top : Top X w)
    (hP : P = 2^d) (lag : a + (2*P)*P + 5*P ≤ b)
    (same : ∀ t < n, trace X (a+t) = trace X (b+t)) :
    n + d ≤ w+b := by
  obtain ⟨i, hi, black⟩ := black_bit top hP (show (2*P)*P + 5*P ≤ b by omega)
  have small : d ≤ P := by rw [hP]; exact Nat.le_of_lt Nat.lt_two_pow_self
  have pos : 0 < P := by rw [hP]; exact Nat.two_pow_pos _
  let j := w+b-(d+i)
  have white : (iter F a X).testBit j = false := (topIter top a).2 j (by unfold j; omega)
  have eq : iter F a X % 2^n = iter F b X % 2^n := by
    apply (modEq_iff_traceEq _ _ n).mpr
    intro t ht
    have e := same t ht
    unfold trace at e
    rw [iterAdd, iterAdd b] at e
    exact e
  apply Nat.le_of_not_lt
  intro bad
  have hj : j < n := by unfold j; omega
  have e := congrArg (fun x => x.testBit j) eq
  have eb : (iter F b X).testBit j = true := black
  simp [Nat.testBit_mod_two_pow, hj, white, eb] at e

end WheelBlackBand
