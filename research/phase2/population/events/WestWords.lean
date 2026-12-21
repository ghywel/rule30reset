import Ruliology.CellularAutomata.Rule30Prize
import Ruliology.CellularAutomata.Rule30Jen

/-!
# The first three event words of every nonpositive column

Column −k first turns black at tick k. Age j is tick k+j. Each entry of `opening` is
a start age and a word in 0,1. A 1 is a birth or survival. A 0 after a 1 is a death.
A 0 after a 0 closes a complete word and is itself omitted.
-/

namespace WestWords
open Ruliology.CellularAutomata.Rule30Jen

def tick (x : Nat) : Nat := (x <<< 2) ^^^ ((x <<< 1) ||| x)

/-- The physical singleton row as a natural number, with site −t at bit 0. -/
def pack : Nat → Nat
  | 0 => 1
  | t+1 => tick (pack t)

theorem bit (t j : Nat) : (pack t).testBit j = cell t (j - (t : Int)) := by
  induction t generalizing j with
  | zero =>
    rw [pack, show (1 : Nat) = 2 ^ 0 by rfl, Nat.testBit_two_pow]
    simp [cell, eq_comm]
  | succ t ih =>
    rw [pack, tick, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
      cell, rule, ih, ih, ih]
    congr 1
    · by_cases h : j ≥ 2
      · simp [h]
        congr 1
        omega
      · rw [cell_eq_false_of_lt t (_ - _ - 1) (by omega)]
        simp [h]
    · congr 1
      · by_cases h : j ≥ 1
        · simp [h]
          congr 1
          omega
        · rw [cell_eq_false_of_lt t ((j : Int) - _) (by omega)]
          simp [h]
      · congr 1
        omega

/-- Agreement of the first 35 bits eight ticks apart is permanent from tick 40. -/
theorem repeat8 (t j : Nat) (ht : 40 ≤ t) (hj : j < 35) :
    (pack (t+8)).testBit j = (pack t).testBit j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction d generalizing j with
  | zero =>
    have h : pack (40+8) % 2^35 = pack 40 % 2^35 := by decide +kernel
    simpa only [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and] using
      congrArg (fun n => n.testBit j) h
  | succ d ih =>
    rw [show 40 + d.succ + 8 = 40+d+8+1 by omega]
    change (tick (pack (40+d+8))).testBit j = (tick (pack (40+d))).testBit j
    simp only [tick, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft,
      ih j hj, ih (j-1) (by omega), ih (j-2) (by omega)]

abbrev Word := Nat × List Nat

/-- Scan age i onward. The second argument stores the current word in reverse.
An unfinished word at the end of the observation is discarded. -/
def scan (i : Nat) (rev : List Nat) : List Bool → List Word
  | [] => []
  | true :: xs => scan (i+1) (1::rev) xs
  | false :: xs =>
    match rev with
    | [] => scan (i+1) [] xs
    | 0 :: ys => (i-rev.length, (0::ys).reverse) :: scan (i+1) [] xs
    | _ :: _ => scan (i+1) (0::rev) xs

/-- At column −k, take the first three complete words in the first 35 ages. -/
def opening (k : Nat) : List Word :=
  (scan 0 [] ((List.range 35).map (fun j => cell (k+j) (-(k : Int))))).take 3

theorem before (k t : Nat) (ht : t < k) : cell t (-(k : Int)) = false :=
  cell_eq_false_of_lt _ _ (by omega)

private def readPacked (k : Nat) : List Word :=
  (scan 0 [] ((List.range 35).map (fun j => (pack (k+j)).testBit j))).take 3

private theorem agrees (k : Nat) : opening k = readPacked k := by
  unfold opening readPacked
  suffices h : (fun j => cell (k+j) (-(k : Int))) =
      (fun j => (pack (k+j)).testBit j) by rw [h]
  funext j
  rw [bit, show (j : Int) - ↑(k+j) = -(k : Int) by omega]

private theorem shifts (k : Nat) (h : 40 ≤ k) : readPacked (k+8) = readPacked k := by
  have eq : (List.range 35).map (fun j => (pack (k+8+j)).testBit j) =
      (List.range 35).map (fun j => (pack (k+j)).testBit j) := by
    apply List.map_congr_left
    intro j hj
    rw [show k+8+j = k+j+8 by omega]
    exact repeat8 _ _ (by omega) (List.mem_range.mp hj)
  unfold readPacked
  rw [eq]

def first (k : Nat) : Word :=
  if k%2 = 0 then (0, [1,1,0,1,1,1,0]) else (0, [1,1,0])

def second (k : Nat) : Word :=
  if k%4 = 0 then (8, [1,1,0])
  else if k%4 = 1 then (4, [1,0,1,0,1,1,1,0,1,1,0,1,0])
  else if k%4 = 2 then (9, [1,1,0,1,0,1,0,1,1,0])
  else (4, [1,0,1,0])

def third (k : Nat) : Word :=
  if k = 0 then (13, [1,0,1,1,0])
  else if k = 1 then (18, [1,0])
  else if k = 2 then (20, [1,0])
  else if k = 3 then (9, [1,0,1,1,1,1,0,1,0,1,1,0,1,0,1,1,1,1,1,0,1,1,0,1,0])
  else if k%4 = 0 then (13, [1,0,1,1,0,1,1,1,1,0])
  else if k%4 = 1 then (20, [1,1,1,1,0])
  else if k%4 = 2 then (22, [1,0])
  else if k%8 = 7 then (9, [1,0,1,1,1,1,0,1,0,1,1,0,1,0,1,1,1,1,1,0])
  else (9, [1,0,1,1,1,1,0,1,0,1,1,0,1,0,1,1,1,1,1,0,1,1,0])

private theorem finite :
    (List.range 48).all (fun k => decide (readPacked k = [first k, second k, third k])) = true := by
  decide +kernel

private theorem table (k : Nat) : readPacked k = [first k, second k, third k] := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : k < 48
    · exact of_decide_eq_true (List.all_eq_true.mp finite k (List.mem_range.mpr h))
    obtain ⟨u,rfl⟩ : ∃ u, k = u+8 := ⟨k-8, by omega⟩
    rw [shifts u (by omega), ih u (by omega)]
    simp [first, second, third, show (u+8)%2 = u%2 by omega,
      show (u+8)%4 = u%4 by omega, show (u+8)%8 = u%8 by omega,
      show u ≠ 0 by omega, show u ≠ 1 by omega, show u ≠ 2 by omega, show u ≠ 3 by omega]

/-- The first three maximal words, with their ages, for all k ≥ 0. -/
theorem classification (k : Nat) : opening k = [first k, second k, third k] :=
  (agrees k).trans (table k)

/-- The length of the second word alone reads the distance modulo four. -/
def decode (w : List Nat) : Nat :=
  if w.length = 3 then 0 else if w.length = 13 then 1 else if w.length = 10 then 2 else 3

theorem second_residue (k : Nat) :
    ((opening k)[1]?).map (fun w => decode w.2) = some (k%4) := by
  rw [classification]
  rcases show k%4 = 0 ∨ k%4 = 1 ∨ k%4 = 2 ∨ k%4 = 3 by omega with h|h|h|h <;>
    simp [second, h, decode]

/-- Among the centre and all western columns, only the centre has 10110 third. -/
theorem centre_iff (k : Nat) :
    ((opening k)[2]?).map Prod.snd = some [1,0,1,1,0] ↔ k = 0 := by
  rw [classification]
  change some (third k).2 = some [1,0,1,1,0] ↔ _
  by_cases h : k = 0
  · subst k
    decide
  · simp only [third, h, ↓reduceIte]
    repeat' first | split | decide

/-- First departure from the centre's colours when k is positive. -/
def delay (k : Nat) : Nat :=
  if k%2 = 1 then 3 else if k%4 = 2 then 8 else 18

private def ok (k j : Nat) : Bool :=
  decide (((pack (k+j)).testBit j = (pack j).testBit j) ↔ j < delay k)

private theorem test :
    (List.range 48).all (fun k => decide (k = 0) ||
      (List.range (delay k+1)).all (ok k)) = true := by decide +kernel

private theorem earlier (k : Nat) (hk : 0 < k) (j : Nat) (hj : j ≤ delay k) :
    ok k j = true := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : k < 48
    · have a := List.all_eq_true.mp test k (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, decide_eq_true_eq, Nat.ne_of_gt hk, false_or] at a
      exact List.all_eq_true.mp a j (List.mem_range.mpr (by omega))
    obtain ⟨u,rfl⟩ : ∃ u, k = u+8 := ⟨k-8, by omega⟩
    have e : delay (u+8) = delay u := by
      simp [delay, show (u+8)%2 = u%2 by omega, show (u+8)%4 = u%4 by omega]
    rw [e] at hj
    have small : j < 35 := by
      unfold delay at hj
      split at hj <;> first | omega | split at hj <;> omega
    unfold ok
    rw [e, show u+8+j = u+j+8 by omega, repeat8 _ _ (by omega) small]
    exact ih u (by omega) (by omega) hj

/-- The centre agrees with column −k exactly until age 3, 8 or 18 according to k.
No agreement after the first discrepancy is asserted or excluded. -/
theorem first_departure (k : Nat) (hk : 0 < k) (j : Nat) (hj : j ≤ delay k) :
    cell (k+j) (-(k : Int)) = cell j 0 ↔ j < delay k := by
  have a := earlier k hk j hj
  unfold ok at a
  rw [decide_eq_true_eq, bit, bit, show (j : Int) - ↑(k+j) = -(k : Int) by omega,
    Int.sub_self] at a
  exact a

end WestWords
