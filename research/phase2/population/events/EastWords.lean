import Ruliology.CellularAutomata.Rule30Prize
import Ruliology.CellularAutomata.Rule30Jen

/-!
# Matching the first four centre words on the east

Column k ≥ 0 first turns black at tick k. Matching n ages includes the closing
empty cell when n = 8, 12, 19 or 22. The spacing is then 32, 64, 256 or 256.
-/

namespace EastWords
open Ruliology.CellularAutomata.Rule30Jen

def tick (x : Nat) : Nat := x ^^^ ((x <<< 1) ||| (x <<< 2))

/-- The physical singleton row, with site t at bit 0. -/
def pack : Nat → Nat
  | 0 => 1
  | t+1 => tick (pack t)

theorem outside : ∀ (t : Nat) (p : Int), (t : Int) < p → cell t p = false
  | 0, p, h => by simp [cell]; omega
  | t+1, p, h => by
    rw [cell, outside t (p-1) (by omega), outside t p (by omega), outside t (p+1) (by omega)]
    rfl

theorem bit (t j : Nat) : (pack t).testBit j = cell t ((t : Int) - j) := by
  induction t generalizing j with
  | zero =>
    rw [pack, show (1 : Nat) = 2 ^ 0 by rfl, Nat.testBit_two_pow]
    simp [cell, eq_comm]
  | succ t ih =>
    rw [pack, tick, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
      cell, rule, ih, ih, ih]
    congr 1
    · congr 1
      omega
    · congr 1
      · by_cases h : j ≥ 1
        · simp [h]
          congr 1
          omega
        · rw [outside t ((↑(t+1) : Int) - _) (by omega)]
          simp [h]
      · by_cases h : j ≥ 2
        · simp [h]
          congr 1
          omega
        · rw [outside t (_ - _ + 1) (by omega)]
          simp [h]

theorem repeat256 (t j : Nat) (hj : j < 22) :
    (pack (t+256)).testBit j = (pack t).testBit j := by
  induction t generalizing j with
  | zero =>
    have h : pack (0+256) % 2^22 = pack 0 % 2^22 := by decide +kernel
    simpa only [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and] using
      congrArg (fun n => n.testBit j) h
  | succ t ih =>
    rw [show t.succ + 256 = t+256+1 by omega]
    change (tick (pack (t+256))).testBit j = (tick (pack t)).testBit j
    simp only [tick, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft,
      ih j hj, ih (j-1) (by omega), ih (j-2) (by omega)]

/-- Physical bits in the first n ages after the front reaches column k. -/
def Matches (k n : Nat) : Prop :=
  ∀ j : Nat, j < n → cell (k+j) (k : Int) = cell j 0

private def agrees (k n : Nat) : Bool :=
  (List.range n).all (fun j => (pack (k+j)).testBit j == (pack j).testBit j)

private theorem matches_iff (k n : Nat) : Matches k n ↔ agrees k n = true := by
  simp [Matches, agrees, List.all_eq_true, bit]

private theorem repeat_agrees (k n : Nat) (h : n ≤ 22) :
    agrees (k+256) n = agrees k n := by
  apply Bool.eq_iff_iff.mpr
  unfold agrees
  rw [List.all_eq_true, List.all_eq_true]
  apply forall_congr'
  intro j
  by_cases hj : j ∈ List.range n
  · rw [show k+256+j = k+j+256 by omega, repeat256 _ _ (by have := List.mem_range.mp hj; omega)]
  · simp [hj]

private def ok (k : Nat) : Prop :=
  (agrees k 8 = true ↔ k%32 = 0) ∧
  (agrees k 12 = true ↔ k%64 = 0) ∧
  (agrees k 19 = true ↔ k%256 = 0) ∧
  (agrees k 22 = true ↔ k%256 = 0)

private instance (k : Nat) : Decidable (ok k) := by unfold ok; infer_instance

private theorem finite : (List.range 256).all (fun k => decide (ok k)) = true := by
  decide +kernel


private theorem table (k : Nat) : ok k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : k < 256
    · exact of_decide_eq_true (List.all_eq_true.mp finite k (List.mem_range.mpr h))
    obtain ⟨u,rfl⟩ : ∃ u, k = u+256 := ⟨k-256, by omega⟩
    unfold ok
    rw [repeat_agrees _ 8 (by decide), repeat_agrees _ 12 (by decide),
      repeat_agrees _ 19 (by decide), repeat_agrees _ 22 (by decide),
      show (u+256)%32 = u%32 by omega, show (u+256)%64 = u%64 by omega,
      show (u+256)%256 = u%256 by omega]
    exact ih u (by omega)

/-- Exact recurrence of the first one, two, three and four centre words with their
original timing and the empty cell closing each last word. -/
theorem spacing (k : Nat) :
    (Matches k 8 ↔ 32 ∣ k) ∧ (Matches k 12 ↔ 64 ∣ k) ∧
    (Matches k 19 ↔ 256 ∣ k) ∧ (Matches k 22 ↔ 256 ∣ k) := by
  simp only [matches_iff, Nat.dvd_iff_mod_eq_zero]
  exact table k

theorem born (k : Nat) : cell k (k : Int) = true := by
  have h : (pack k).testBit 0 = true := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pack, tick, Nat.testBit_xor, ih, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.testBit_shiftLeft]
      rfl
  rw [bit] at h
  simpa using h

end EastWords
