import ColumnControl

namespace Rule30ColumnControl
open Ruliology.CellularAutomata

/-! ### Independent messages with bounded discrepancy in every watched column -/

/-- Each symbol is a pair of opposite blocks. Block length is `d`, frame length `2*d`. -/
private def pulse (d : Nat) (b : Nat → Bool) (t : Nat) : Int :=
  if t % (2*d) < d then spin (b (t/(2*d))) else -spin (b (t/(2*d)))

private theorem pulse_part (d : Nat) (hd : 0 < d) (b : Nat → Bool) (k : Nat) :
    sumFrom (pulse d b) (2*d*k) d = d * spin (b k) ∧
    sumFrom (pulse d b) (2*d*k+d) d = d * -spin (b k) := by
  constructor
  · rw [← sumFrom_const _ (2*d*k)]
    refine sumFrom_congr fun t h j => ?_
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
    have a : r < d := by omega
    have c : r < 2*d := by omega
    simp only [pulse, Nat.mul_add_mod, Nat.mul_add_div (show 2*d > 0 by omega),
      Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c, Nat.add_zero, a, ite_true]
  · rw [← sumFrom_const _ (2*d*k+d)]
    refine sumFrom_congr fun t h j => ?_
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 2*d*k ≤ t by omega)
    have a : ¬ r < d := by omega
    have c : r < 2*d := by omega
    simp only [pulse, Nat.mul_add_mod, Nat.mul_add_div (show 2*d > 0 by omega),
      Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c, Nat.add_zero, a, ite_false]

private theorem pulse_unit (d : Nat) (b : Nat → Bool) (t : Nat) :
    -1 ≤ pulse d b t ∧ pulse d b t ≤ 1 := by
  have h := spin_abs (b (t/(2*d)))
  unfold pulse; split <;> omega

private theorem pulse_bounded (d : Nat) (hd : 0 < d) (b : Nat → Bool) (n : Nat) :
    -(2*d : Int) ≤ sumFrom (pulse d b) 0 n ∧ sumFrom (pulse d b) 0 n ≤ 2*d := by
  have zero (k : Nat) : sumFrom (pulse d b) 0 (2*d*k) = 0 := by
    induction k with
    | zero => simp [sumFrom]
    | succ k ih =>
      rw [Nat.mul_succ, show 2*d*k+2*d = 2*d*k+(d+d) by omega, sumFrom_split, ih,
          Nat.zero_add, sumFrom_split, (pulse_part d hd b k).1, (pulse_part d hd b k).2]
      grind
  have e := Nat.div_add_mod n (2*d)
  have m := Nat.mod_lt n (show 2*d > 0 by omega)
  have a := abs_sum (c := 1) (k := 2*d*(n/(2*d))) (n := n%(2*d))
      (fun t _ _ => pulse_unit d b t)
  have z : sumFrom (pulse d b) 0 n =
      sumFrom (pulse d b) (2*d*(n/(2*d))) (n%(2*d)) := by
    conv => lhs; rw [← e]
    rw [sumFrom_split, zero, Nat.zero_add, Int.zero_add]
  rw [z]
  omega

/-- Number of substituted readings in a time block. -/
def changes (a y : Nat → Bool) (start len : Nat) : Int :=
  sumFrom (fun t => if a t = y t then 0 else 1) start len

private theorem spin_edit (a y : Nat → Bool) (s len : Nat) :
    -(2*changes a y s len) ≤ sumFrom (fun t => spin (y t)) s len - sumFrom (fun t => spin (a t)) s len ∧
    sumFrom (fun t => spin (y t)) s len - sumFrom (fun t => spin (a t)) s len ≤ 2*changes a y s len := by
  induction len generalizing s with
  | zero => simp [changes,sumFrom]
  | succ len ih =>
    have h := ih (s+1)
    simp only [changes,sumFrom] at h ⊢
    cases a s <;> cases y s <;> simp [spin] at h ⊢ <;> omega

/-- Decode by testing whether the first half of a frame has more black ticks than the second. -/
def readFrame (y : Nat → Bool) (d k : Nat) : Bool :=
  decide (sumFrom (fun t => spin (y t)) (2*d*k+d) d < sumFrom (fun t => spin (y t)) (2*d*k) d)

private theorem recover {q K e : Int} (hq : 0 < q) (he : K < e) {d : Nat}
    (hd : 0 < d) (size : (d:Int) = 4 * q * e)
    {a b : Nat → Bool}
    (fit : ∀ n, -(K*q) ≤ q * sumFrom (fun t => spin (a t)) 0 n - sumFrom (pulse d b) 0 n ∧
       q * sumFrom (fun t => spin (a t)) 0 n - sumFrom (pulse d b) 0 n ≤ K*q)
    (k : Nat) (y : Nat → Bool) (few : changes a y (2*d*k) (2*d) ≤ 2*e) :
    readFrame y d k = b k := by
  have each (s : Nat) :
      -(2*K*q) ≤ q * sumFrom (fun t => spin (y t)) s d - sumFrom (pulse d b) s d +
          2 * q * changes a y s d ∧
      q * sumFrom (fun t => spin (y t)) s d - sumFrom (pulse d b) s d -
          2 * q * changes a y s d ≤ 2*K*q := by
    have p := fit s
    have l := fit (s+d)
    rw [sumFrom_split, sumFrom_split, Nat.zero_add] at l
    have ed := spin_edit a y s d
    have lo := Int.mul_le_mul_of_nonneg_left ed.1 (Int.le_of_lt hq)
    have hi := Int.mul_le_mul_of_nonneg_left ed.2 (Int.le_of_lt hq)
    constructor <;> grind
  have A := each (2*d*k)
  have B := each (2*d*k+d)
  rw [(pulse_part d hd b k).1] at A
  rw [(pulse_part d hd b k).2] at B
  have gap := Int.mul_lt_mul_of_pos_left he hq
  have ne : changes a y (2*d*k) d + changes a y (2*d*k+d) d ≤ 2*e := by
    unfold changes at *
    rw [show 2*d = d+d by omega, sumFrom_split] at few
    rw [show d+d=2*d by omega] at few
    exact few
  have err := Int.mul_le_mul_of_nonneg_left ne (Int.le_of_lt hq)
  unfold readFrame
  cases h : b k
  · rw [h, show spin false = -1 from rfl] at A B
    apply decide_eq_false
    apply Int.not_lt.mpr
    apply Int.le_of_mul_le_mul_left _ hq
    grind
  · rw [h, show spin true = 1 from rfl] at A B
    apply decide_eq_true
    apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt hq)
    grind

/-- At every positive width, w independent binary messages are recoverable by comparing the two
halves of a frame, even with up to 2e substituted observations per site in each 8·inverseRadius(w)·e ticks.
All w spin sums stay bounded by 9e for all time. The same e works for every right half and
every assignment of the messages. -/
theorem channels (w : Nat) (hw : 0 < w) :
    ∃ e : Nat, 0 < e ∧ ∀ (R : Int → Bool) (b : Nat → Nat → Bool), ∃ x : Int → Bool,
      (∀ j, 0 ≤ j → x j = R j) ∧
      ∀ i : Nat, i < w →
        (∀ n, -(9*(e:Int)) ≤ lead x i n ∧ lead x i n ≤ 9*(e:Int)) ∧
        let d := 4*(inverseRadius w).toNat*e
        ∀ (k : Nat) (y : Nat → Bool), changes (fun t => Rule30Realization.evol x t i) y (2*d*k) (2*d) ≤ 2*(e:Int) →
          readFrame y d k = b i k := by
  obtain ⟨K, pick⟩ := control w hw
  let e := K.toNat + 1
  let q := inverseRadius w
  let d : Nat := 4*(inverseRadius w).toNat*e
  have he : K < (e:Int) := by unfold e; omega
  have hq : 0 < q := inverseRadius_pos hw
  have ep : 0 < e := by unfold e; omega
  have pos : 0 < (inverseRadius w).toNat := by have := inverseRadius_pos hw; omega
  have hd : 0 < d := Nat.mul_pos (Nat.mul_pos (by decide) pos) ep
  have size : (d:Int) = 4 * q * e := by
    have cast : ((inverseRadius w).toNat:Int) = q := by unfold q at *; omega
    simp [d,cast]
  refine ⟨e, ep, fun R b => ?_⟩
  obtain ⟨x, right, fit⟩ := pick R q (fun i => pulse d (b i)) hq
    (fun i t _ => by
      have u := pulse_unit d (b i) t
      change -q ≤ q*_ ∧ q*_ ≤ q
      have a := Int.mul_le_mul_of_nonneg_left u.1 (Int.le_of_lt hq)
      have c := Int.mul_le_mul_of_nonneg_left u.2 (Int.le_of_lt hq)
      constructor <;> grind)
  refine ⟨x, right, fun i hi => ⟨fun n => ?_, recover hq he hd size (fit i hi)⟩⟩
  have f := fit i hi n
  have h := pulse_bounded d hd (b i) n
  have u := Int.mul_lt_mul_of_pos_left he hq
  unfold lead
  constructor <;> apply Int.le_of_mul_le_mul_left _ hq <;> grind

/-- An initial western segment of length L·n distinguishes all 2^(w·n) choices of n bits per site.
The right half is prescribed, and all watched columns have bounded discrepancy for all time. -/
theorem channel_separation (w : Nat) (hw : 0 < w) :
    ∃ L : Nat, 0 < L ∧ ∃ K : Int, ∀ R : Int → Bool,
      ∃ code : (Nat → Nat → Bool) → Int → Bool,
        (∀ b, ∀ j, 0 ≤ j → code b j = R j) ∧
        (∀ b, ∀ i : Nat, i < w → ∀ n, -K ≤ lead (code b) i n ∧ lead (code b) i n ≤ K) ∧
        ∀ (n : Nat) (b c : Nat → Nat → Bool),
          (∃ i, i < w ∧ ∃ k, k < n ∧ b i k ≠ c i k) →
          ∃ j : Int, -((L*n : Nat) : Int) < j ∧ j < 0 ∧ code b j ≠ code c j := by
  obtain ⟨e, ep, enc⟩ := channels w hw
  let d := 4*(inverseRadius w).toNat*e
  have pos : 0 < (inverseRadius w).toNat := by have := inverseRadius_pos hw; omega
  have hd : 0 < d := Nat.mul_pos (Nat.mul_pos (by decide) pos) ep
  refine ⟨2*d, by omega, 9*e, fun R => ?_⟩
  let code := fun b => Classical.choose (enc R b)
  have spec b := Classical.choose_spec (enc R b)
  refine ⟨code, fun b => (spec b).1, fun b i hi => ((spec b).2 i hi).1, ?_⟩
  rintro n b c ⟨i,hi,k,hk,ne⟩
  have ok (m : Nat → Nat → Bool) : readFrame (fun t => Rule30Realization.evol (code m) t i) d k = m i k := by
    apply ((spec m).2 i hi).2 k
    unfold code
    simp [changes,sumFrom_const]; omega
  apply Classical.byContradiction; intro h
  apply ne
  rw [← ok b, ← ok c]
  have stop : 2*d*k + 2*d ≤ 2*d*n := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hk
  have same (s : Nat) (bound : s+d ≤ 2*d*n) :
      sumFrom (fun t => spin (Rule30Realization.evol (code b) t i)) s d =
        sumFrom (fun t => spin (Rule30Realization.evol (code c) t i)) s d := by
    refine sumFrom_congr fun t _ ht => congrArg spin (Rule30LightCone.evol_window ?_)
    intro j lo _
    by_cases west : j < 0
    · apply Classical.byContradiction; intro neg
      exact h ⟨j, by omega, west, neg⟩
    · exact ((spec b).1 j (by omega)).trans ((spec c).1 j (by omega)).symm
  unfold readFrame
  rw [same (2*d*k+d) (by omega), same (2*d*k) (by omega)]

end Rule30ColumnControl
#print axioms Rule30ColumnControl.channels
#print axioms Rule30ColumnControl.channel_separation
