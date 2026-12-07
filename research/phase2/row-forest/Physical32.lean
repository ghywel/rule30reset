import Lean.Elab.Command
import Ruliology.CellularAutomata.Rule30UniversalLeftSide

namespace M269.Physical32

open Ruliology.CellularAutomata
open Rule30UniversalLeftSide (stepK rowAt stepK_bit_zero stepK_bit_one stepK_bit_step)
open Rule30Diagonals (D D_zero D_one D_step)

def covered (w t : Nat) : Bool :=
  (92352 ≤ t && w < 69041) || (112695 ≤ t && w < 84377) ||
  (117210 ≤ t && w < 87770) || (118221 ≤ t && w < 88530) ||
  (118458 ≤ t && w < 88708) || (118514 ≤ t && w < 88751) ||
  (118528 ≤ t && w < 88756)

theorem covered_mono {w t u : Nat} (h : covered w t = true) (le : t ≤ u) :
    covered w u = true := by
  simp [covered] at *; omega

theorem covered_width {w t : Nat} (h : covered w t = true) : w < 88756 := by
  simp [covered] at h; omega

private theorem seed_bits (t j : Nat) (hj : j < 88756) :
    (rowAt 88756 1 t).testBit j = D j t := by
  induction t generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => simp [rowAt, Nat.testBit_succ, D, Rule30Jen.cell] <;> omega
  | succ t ih =>
    cases j with
    | zero => rw [rowAt, stepK_bit_zero (by decide), ih 0 (by decide), D_zero, D_zero]
    | succ j =>
      cases j with
      | zero => rw [rowAt, stepK_bit_one (by decide), ih 0 (by decide), D_zero, D_one]; rfl
      | succ j => rw [rowAt, stepK_bit_step hj, ih j (by omega), ih (j+1) (by omega), ih (j+2) hj, D_step]

private theorem add_time (K v a : Nat) : ∀ b, rowAt K v (a+b) = rowAt K (rowAt K v a) b
  | 0 => rfl
  | b+1 => by rw [← Nat.add_assoc, rowAt, rowAt, add_time K v a b]

/-- A finite return of the length-W prefix persists at every later tick since
wheel j depends only on wheels at or below j. -/
private theorem propagate {K W x y : Nat} (hK : W ≤ K)
    (base : x % 2^W = y % 2^W) (n j : Nat) (hj : j < W) :
    (rowAt K x n).testBit j = (rowAt K y n).testBit j := by
  induction n generalizing j with
  | zero =>
    have eq := congrArg (fun u : Nat => u.testBit j) base
    simpa [rowAt, Nat.testBit_mod_two_pow, hj] using eq
  | succ n ih =>
    cases j with
    | zero => simp only [rowAt, stepK_bit_zero (by omega : 0 < K), ih 0 hj]
    | succ j =>
      cases j with
      | zero => simp only [rowAt, stepK_bit_one (by omega : 1 < K), ih 0 (by omega), ih 1 hj]
      | succ j => simp only [rowAt, stepK_bit_step (by omega : j+2 < K), ih j (by omega), ih (j+1) (by omega), ih (j+2) hj]

private theorem use_return {T W c : Nat} (bounds : W ≤ 88756)
    (start : rowAt 88756 1 T = c)
    (ret : (rowAt 88756 c 32) % 2^W = c % 2^W)
    {t j : Nat} (old : T ≤ t) (fit : j < W) : D j (t+32) = D j t := by
  let n := t - T
  have ht : t = T+n := by dsimp [n]; omega
  have hg : t+32 = T+32+n := by omega
  have hj : j < 88756 := by omega
  rw [← seed_bits _ _ hj, ← seed_bits _ _ hj, hg, ht, add_time _ _ (T+32) n, add_time _ _ T 32, add_time _ _ T n, start]
  exact propagate bounds ret n j fit

/-- Binary iteration keeps kernel evaluation at logarithmic call-stack depth. -/
private def repeat2 (f : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, v => v
  | k+1, n, v =>
    let q := repeat2 f k (n/2) (repeat2 f k (n/2) v)
    if n%2=1 then f q else q

private theorem repeat2_eq (K : Nat) : ∀ k n v, n < 2^k →
    repeat2 (stepK K) k n v = rowAt K v n
  | 0,n,v,h => by
    have : n=0 := by simp at h; omega
    subst this; rfl
  | k+1,n,v,h => by
    have hlt : n / 2 < 2 ^ k := by rw [Nat.pow_succ] at h; omega
    have eq : repeat2 (stepK K) k (n/2) (repeat2 (stepK K) k (n/2) v) = rowAt K v (n/2+n/2) := by
      rw [repeat2_eq K k (n/2) v hlt, repeat2_eq K k (n/2) _ hlt, add_time]
    simp only [repeat2, eq]
    split
    · have nn : n=n/2+n/2+1 := by omega
      change rowAt K v (n/2+n/2+1) = rowAt K v n
      rw [←nn]
    · congr 1; omega

set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 4000


/- The elaborator proposes intermediate rows as literals. Each value is
subsequently checked against the seed by kernel reduction of ordinary Rule 30. -/
open Lean Elab Command in
elab "#suggest_singleton_rows" : command => do
  let width := 88756
  let mask := 2^width - 1
  let mut row := 1
  let mut previous := 0
  for tick in ([8000, 16000, 24000, 32000, 40000, 48000, 56000, 64000, 72000, 80000, 88000, 92352, 96000, 104000, 112000, 112695, 117210, 118221, 118458, 118514, 118528] : List Nat) do
    for _ in [previous:tick] do
      row := ((row <<< 2) ^^^ ((row <<< 1) ||| row)) &&& mask
    let name := mkIdent (Name.mkSimple s!"snap{tick}")
    let value := Syntax.mkNumLit (toString row)
    elabCommand (← `(private def $name : Nat := $value))
    previous := tick

#suggest_singleton_rows

private theorem chunk8000 : rowAt 88756 1 8000 = snap8000 := by
  rw [←repeat2_eq 88756 13 8000 1 (by decide)]
  decide +kernel
private theorem at8000 : rowAt 88756 1 8000 = snap8000 := chunk8000
private theorem chunk16000 : rowAt 88756 snap8000 8000 = snap16000 := by
  rw [←repeat2_eq 88756 13 8000 snap8000 (by decide)]
  decide +kernel
private theorem at16000 : rowAt 88756 1 16000 = snap16000 := by
  change rowAt 88756 1 (8000+8000) = _
  rw [add_time, at8000, chunk16000]
private theorem chunk24000 : rowAt 88756 snap16000 8000 = snap24000 := by
  rw [←repeat2_eq 88756 13 8000 snap16000 (by decide)]
  decide +kernel
private theorem at24000 : rowAt 88756 1 24000 = snap24000 := by
  change rowAt 88756 1 (16000+8000) = _
  rw [add_time, at16000, chunk24000]
private theorem chunk32000 : rowAt 88756 snap24000 8000 = snap32000 := by
  rw [←repeat2_eq 88756 13 8000 snap24000 (by decide)]
  decide +kernel
private theorem at32000 : rowAt 88756 1 32000 = snap32000 := by
  change rowAt 88756 1 (24000+8000) = _
  rw [add_time, at24000, chunk32000]
private theorem chunk40000 : rowAt 88756 snap32000 8000 = snap40000 := by
  rw [←repeat2_eq 88756 13 8000 snap32000 (by decide)]
  decide +kernel
private theorem at40000 : rowAt 88756 1 40000 = snap40000 := by
  change rowAt 88756 1 (32000+8000) = _
  rw [add_time, at32000, chunk40000]
private theorem chunk48000 : rowAt 88756 snap40000 8000 = snap48000 := by
  rw [←repeat2_eq 88756 13 8000 snap40000 (by decide)]
  decide +kernel
private theorem at48000 : rowAt 88756 1 48000 = snap48000 := by
  change rowAt 88756 1 (40000+8000) = _
  rw [add_time, at40000, chunk48000]
private theorem chunk56000 : rowAt 88756 snap48000 8000 = snap56000 := by
  rw [←repeat2_eq 88756 13 8000 snap48000 (by decide)]
  decide +kernel
private theorem at56000 : rowAt 88756 1 56000 = snap56000 := by
  change rowAt 88756 1 (48000+8000) = _
  rw [add_time, at48000, chunk56000]
private theorem chunk64000 : rowAt 88756 snap56000 8000 = snap64000 := by
  rw [←repeat2_eq 88756 13 8000 snap56000 (by decide)]
  decide +kernel
private theorem at64000 : rowAt 88756 1 64000 = snap64000 := by
  change rowAt 88756 1 (56000+8000) = _
  rw [add_time, at56000, chunk64000]
private theorem chunk72000 : rowAt 88756 snap64000 8000 = snap72000 := by
  rw [←repeat2_eq 88756 13 8000 snap64000 (by decide)]
  decide +kernel
private theorem at72000 : rowAt 88756 1 72000 = snap72000 := by
  change rowAt 88756 1 (64000+8000) = _
  rw [add_time, at64000, chunk72000]
private theorem chunk80000 : rowAt 88756 snap72000 8000 = snap80000 := by
  rw [←repeat2_eq 88756 13 8000 snap72000 (by decide)]
  decide +kernel
private theorem at80000 : rowAt 88756 1 80000 = snap80000 := by
  change rowAt 88756 1 (72000+8000) = _
  rw [add_time, at72000, chunk80000]
private theorem chunk88000 : rowAt 88756 snap80000 8000 = snap88000 := by
  rw [←repeat2_eq 88756 13 8000 snap80000 (by decide)]
  decide +kernel
private theorem at88000 : rowAt 88756 1 88000 = snap88000 := by
  change rowAt 88756 1 (80000+8000) = _
  rw [add_time, at80000, chunk88000]
private theorem chunk92352 : rowAt 88756 snap88000 4352 = snap92352 := by
  rw [←repeat2_eq 88756 13 4352 snap88000 (by decide)]
  decide +kernel
private theorem at92352 : rowAt 88756 1 92352 = snap92352 := by
  change rowAt 88756 1 (88000+4352) = _
  rw [add_time, at88000, chunk92352]
private theorem chunk96000 : rowAt 88756 snap92352 3648 = snap96000 := by
  rw [←repeat2_eq 88756 12 3648 snap92352 (by decide)]
  decide +kernel
private theorem at96000 : rowAt 88756 1 96000 = snap96000 := by
  change rowAt 88756 1 (92352+3648) = _
  rw [add_time, at92352, chunk96000]
private theorem chunk104000 : rowAt 88756 snap96000 8000 = snap104000 := by
  rw [←repeat2_eq 88756 13 8000 snap96000 (by decide)]
  decide +kernel
private theorem at104000 : rowAt 88756 1 104000 = snap104000 := by
  change rowAt 88756 1 (96000+8000) = _
  rw [add_time, at96000, chunk104000]
private theorem chunk112000 : rowAt 88756 snap104000 8000 = snap112000 := by
  rw [←repeat2_eq 88756 13 8000 snap104000 (by decide)]
  decide +kernel
private theorem at112000 : rowAt 88756 1 112000 = snap112000 := by
  change rowAt 88756 1 (104000+8000) = _
  rw [add_time, at104000, chunk112000]
private theorem chunk112695 : rowAt 88756 snap112000 695 = snap112695 := by
  rw [←repeat2_eq 88756 10 695 snap112000 (by decide)]
  decide +kernel
private theorem at112695 : rowAt 88756 1 112695 = snap112695 := by
  change rowAt 88756 1 (112000+695) = _
  rw [add_time, at112000, chunk112695]
private theorem chunk117210 : rowAt 88756 snap112695 4515 = snap117210 := by
  rw [←repeat2_eq 88756 13 4515 snap112695 (by decide)]
  decide +kernel
private theorem at117210 : rowAt 88756 1 117210 = snap117210 := by
  change rowAt 88756 1 (112695+4515) = _
  rw [add_time, at112695, chunk117210]
private theorem chunk118221 : rowAt 88756 snap117210 1011 = snap118221 := by
  rw [←repeat2_eq 88756 10 1011 snap117210 (by decide)]
  decide +kernel
private theorem at118221 : rowAt 88756 1 118221 = snap118221 := by
  change rowAt 88756 1 (117210+1011) = _
  rw [add_time, at117210, chunk118221]
private theorem chunk118458 : rowAt 88756 snap118221 237 = snap118458 := by
  rw [←repeat2_eq 88756 8 237 snap118221 (by decide)]
  decide +kernel
private theorem at118458 : rowAt 88756 1 118458 = snap118458 := by
  change rowAt 88756 1 (118221+237) = _
  rw [add_time, at118221, chunk118458]
private theorem chunk118514 : rowAt 88756 snap118458 56 = snap118514 := by
  rw [←repeat2_eq 88756 6 56 snap118458 (by decide)]
  decide +kernel
private theorem at118514 : rowAt 88756 1 118514 = snap118514 := by
  change rowAt 88756 1 (118458+56) = _
  rw [add_time, at118458, chunk118514]
private theorem chunk118528 : rowAt 88756 snap118514 14 = snap118528 := by
  rw [←repeat2_eq 88756 4 14 snap118514 (by decide)]
  decide +kernel
private theorem at118528 : rowAt 88756 1 118528 = snap118528 := by
  change rowAt 88756 1 (118514+14) = _
  rw [add_time, at118514, chunk118528]
private theorem ret92352 : (rowAt 88756 snap92352 32) % 2^69041 = snap92352 % 2^69041 := by decide +kernel
private theorem ret112695 : (rowAt 88756 snap112695 32) % 2^84377 = snap112695 % 2^84377 := by decide +kernel
private theorem ret117210 : (rowAt 88756 snap117210 32) % 2^87770 = snap117210 % 2^87770 := by decide +kernel
private theorem ret118221 : (rowAt 88756 snap118221 32) % 2^88530 = snap118221 % 2^88530 := by decide +kernel
private theorem ret118458 : (rowAt 88756 snap118458 32) % 2^88708 = snap118458 % 2^88708 := by decide +kernel
private theorem ret118514 : (rowAt 88756 snap118514 32) % 2^88751 = snap118514 % 2^88751 := by decide +kernel
private theorem ret118528 : (rowAt 88756 snap118528 32) % 2^88756 = snap118528 % 2^88756 := by decide +kernel
/-- Exact singleton prefix at the common phase-zero epoch. -/
def epochRow : Nat := snap118528

theorem epochRow_eq : epochRow = rowAt 88756 1 118528 := at118528.symm

theorem sample_row {w : Nat} (hw : w < 88756) (offset : Nat) :
    D w (118528 + offset) = (rowAt 88756 epochRow offset).testBit w := by
  rw [← seed_bits _ w hw, add_time 88756 1 118528 offset, ← epochRow_eq]

theorem physical_clock {w t : Nat} (h : covered w t = true) : D w (t+32) = D w t := by
  simp only [covered, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ((((((h|h)|h)|h)|h)|h)|h)
  · exact use_return (by decide) at92352 ret92352 h.1 h.2
  · exact use_return (by decide) at112695 ret112695 h.1 h.2
  · exact use_return (by decide) at117210 ret117210 h.1 h.2
  · exact use_return (by decide) at118221 ret118221 h.1 h.2
  · exact use_return (by decide) at118458 ret118458 h.1 h.2
  · exact use_return (by decide) at118514 ret118514 h.1 h.2
  · exact use_return (by decide) at118528 ret118528 h.1 h.2

#print axioms physical_clock
end M269.Physical32
